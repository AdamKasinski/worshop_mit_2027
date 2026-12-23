using Graphs
using NearestNeighbors


function node_orientation(g::SimpleDiGraph, coord::Dict, v::Int)
    ins, outs = inneighbors(g, v), outneighbors(g, v)
    (isempty(ins) || isempty(outs)) && return nothing
    ie = sum(coord[u].east  for u in ins)  / length(ins)
    in_ = sum(coord[u].north for u in ins)  / length(ins)
    oe = sum(coord[w].east  for w in outs) / length(outs)
    on = sum(coord[w].north for w in outs) / length(outs)
    dx, dy = oe - ie, on - in_
    d = hypot(dx, dy)
    d < 1e-9 ? nothing : (dx / d, dy / d)
end


function merge_clusters(g::SimpleDiGraph, coord::Dict{Int,T};
                        radius::Float64        = 10.0,
                        respect_direction::Bool = false,
                        collinear_deg::Float64  = 30.0,
                        verbose::Bool           = false) where {T}
    ids = sort(collect(keys(coord)))
    n   = length(ids)
    pts = Array{Float64}(undef, 2, n)
    for (i, v) in enumerate(ids)
        pts[1, i] = coord[v].east
        pts[2, i] = coord[v].north
    end
    tree = KDTree(pts)

    ori = respect_direction ?
          Dict(v => node_orientation(g, coord, v) for v in ids) :
          Dict{Int,Union{Nothing,Tuple{Float64,Float64}}}()
    cthr = cosd(collinear_deg)
    collinear(a, b) = (a === nothing || b === nothing) ? true :
                      abs(a[1]*b[1] + a[2]*b[2]) >= cthr

    parent = collect(1:n)
    find(x) = parent[x] == x ? x : (parent[x] = find(parent[x]))
    uni(x, y) = begin
        rx, ry = find(x), find(y)
        rx == ry || (parent[max(rx, ry)] = min(rx, ry))
    end
    for i in 1:n, j in inrange(tree, pts[:, i], radius)
        j == i && continue
        (!respect_direction || collinear(ori[ids[i]], ori[ids[j]])) && uni(i, j)
    end

    members = Dict{Int,Vector{Int}}()
    for i in 1:n; push!(get!(members, find(i), Int[]), i); end

    proto    = coord[first(ids)]
    rep      = Dict{Int,Int}()
    newcoord = Dict{Int,typeof(proto)}()
    for (k, mem) in enumerate(values(members))
        e  = sum(coord[ids[m]].east  for m in mem) / length(mem)
        nn = sum(coord[ids[m]].north for m in mem) / length(mem)
        newcoord[k] = typeof(proto)(e, nn, 0.0)
        for m in mem; rep[ids[m]] = k; end
    end

    h = SimpleDiGraph(length(members))
    for ed in edges(g)
        a, b = rep[src(ed)], rep[dst(ed)]
        a != b && add_edge!(h, a, b)
    end

    if verbose
        sizes = [length(m) for m in values(members)]
        @info "merge_clusters" radius respect_direction nodes_in=n nodes_out=nv(h) clusters_gt1=count(>(1), sizes) largest=maximum(sizes)
    end
    return h, newcoord
end

function contract_passthroughs(g::SimpleDiGraph, coord::Dict{Int,T};
                               verbose::Bool = false) where {T}
    out   = Dict(v => Set(outneighbors(g, v)) for v in vertices(g))
    inn   = Dict(v => Set(inneighbors(g, v))  for v in vertices(g))
    alive = Set(vertices(g))

    addE!(a, b) = (push!(out[a], b); push!(inn[b], a))
    remE!(a, b) = (delete!(out[a], b); delete!(inn[b], a))

    classify(v) = begin
        I, O = inn[v], out[v]
        if length(I) == 1 && length(O) == 1
            a, b = first(I), first(O)
            a != b ? (:oneway, a, b) : nothing          # leave U-turn stub
        elseif length(I) == 2 && length(O) == 2 && I == O
            a, b = collect(I)
            (:twoway, a, b)
        else
            nothing
        end
    end

    n_one = 0; n_two = 0
    queue = collect(vertices(g)); inq = Set(queue)
    while !isempty(queue)
        v = pop!(queue); delete!(inq, v)
        v in alive || continue
        cl = classify(v); cl === nothing && continue
        kind, a, b = cl
        if kind == :oneway
            remE!(a, v); remE!(v, b)
            a != b && addE!(a, b)
            n_one += 1
        else
            remE!(a, v); remE!(b, v); remE!(v, a); remE!(v, b)
            addE!(a, b); addE!(b, a)
            n_two += 1
        end
        out[v] = Set{Int}(); inn[v] = Set{Int}(); delete!(alive, v)
        for nb in (a, b)
            if nb in alive && !(nb in inq); push!(queue, nb); push!(inq, nb); end
        end
    end

    keep  = sort(collect(alive))
    relbl = Dict(v => i for (i, v) in enumerate(keep))
    h = SimpleDiGraph(length(keep))
    for v in keep, w in out[v]
        add_edge!(h, relbl[v], relbl[w])
    end
    newcoord = Dict(relbl[v] => coord[v] for v in keep)

    if verbose
        @info "contract_passthroughs" oneway=n_one twoway=n_two nodes_in=nv(g) nodes_out=nv(h)
    end
    return h, newcoord
end


function clean_directed(g::SimpleDiGraph, coord::Dict;
                        radius::Float64        = 10.0,
                        respect_direction::Bool = false,
                        collinear_deg::Float64  = 30.0,
                        verbose::Bool           = false)
    g1, c1 = merge_clusters(g, coord; radius = radius,
                            respect_direction = respect_direction,
                            collinear_deg = collinear_deg, verbose = verbose)
    g2, c2 = contract_passthroughs(g1, c1; verbose = verbose)
    return g2, c2
end


"""
    drop_small_components(g::SimpleDiGraph, coord::Dict; min_size::Int = 0)

Remove disconnected islands (weakly-connected components). With min_size = 0
keeps ONLY the largest component; with min_size = k keeps every component of
at least k nodes. Weak connectivity on purpose: one-way stubs stay, physically
separated fragments go.
"""
function drop_small_components(g::SimpleDiGraph, coord::Dict{Int,T};
                               min_size::Int = 0, verbose::Bool = false) where {T}
    comps = strongly_connected_components(g) #weakly_connected_components
    keep_nodes = if min_size <= 0
        comps[argmax(length.(comps))]
    else
        reduce(vcat, [c for c in comps if length(c) >= min_size]; init = Int[])
    end
    isempty(keep_nodes) && error("no component satisfies min_size = $min_size")
    keep_nodes = sort(keep_nodes)

    sub, _ = induced_subgraph(g, keep_nodes)      # relabels to 1:m
    newcoord = Dict(i => coord[keep_nodes[i]] for i in 1:length(keep_nodes))

    if verbose
        sizes = sort(length.(comps), rev = true)
        @info "drop_small_components" components=length(comps) sizes=sizes[1:min(6,end)] kept_nodes=nv(sub) dropped=nv(g)-nv(sub)
    end
    return sub, newcoord
end