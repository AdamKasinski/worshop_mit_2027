using JSON3
using Graphs
using Random
using Statistics
using Printf

Base.@kwdef struct Params
    json_path::String       = "city_reference.json"
    level::String           = "level1"
    vmax::Float64           = 13.89
    vmin::Float64           = 1.39
    headway::Float64        = 7.5
    min_capacity::Int       = 10
    capacity_mult::Int      = 25
    centre_mode::Symbol     = :radius
    centre_radii::Vector{Float64} = [250.0, 500.0, 750.0, 1000.0]
    centre_k::Int           = 10
    K::Int                  = 2500
    vot_high::Float64       = 3.0
    p_high::Float64         = 0.5
    p_through::Float64      = 0.0
    periphery_radius::Float64 = 1200.0
    fees::Vector{Float64}   = [0, 15, 30, 45, 60, 90, 120, 180, 240, 360, 480]
    reps::Int               = 30
    seed::Int               = 2021222
end

struct Network
    n::Int
    xy::Vector{Tuple{Float64,Float64}}
    esrc::Vector{Int}
    edst::Vector{Int}
    elen::Vector{Float64}
    ecap::Vector{Float64}
    out::Vector{Vector{Int}}
end

function load_network(p::Params)
    data = JSON3.read(read(p.json_path, String))[Symbol(p.level)]
    coords = Dict(Int(nd[1]) => (Float64(nd[2].east), Float64(nd[2].north)) for nd in data.nodes)
    ids = sort(collect(keys(coords)))
    idx = Dict(id => i for (i, id) in enumerate(ids))
    raw_edges = [(idx[Int(e[1])], idx[Int(e[2])]) for e in data.edges]

    g = SimpleDiGraph(length(ids))
    for (a, b) in raw_edges
        add_edge!(g, a, b)
    end
    comps = strongly_connected_components(g)
    keep = sort(comps[argmax(length.(comps))])
    newidx = Dict(v => i for (i, v) in enumerate(keep))
    xy = [coords[ids[v]] for v in keep]

    esrc = Int[]; edst = Int[]; elen = Float64[]
    for (a, b) in raw_edges
        u = get(newidx, a, 0); v = get(newidx, b, 0)
        (u == 0 || v == 0) && continue
        push!(esrc, u); push!(edst, v)
        push!(elen, hypot(xy[u][1] - xy[v][1], xy[u][2] - xy[v][2]))
    end
    ecap = [Float64(max(p.min_capacity, round(Int, L / p.headway)) * p.capacity_mult) for L in elen]
    out = [Int[] for _ in 1:length(keep)]
    for i in eachindex(esrc)
        push!(out[esrc[i]], i)
    end
    return Network(length(keep), xy, esrc, edst, elen, ecap, out)
end

function edge_time(net::Network, p::Params, e::Int, load::Float64)
    ratio = load / net.ecap[e]
    V = ratio > 1.0 ? p.vmin / max(load - net.ecap[e], 1.0)^(1/8) :
                      p.vmax - ratio * (p.vmax - p.vmin)
    return net.elen[e] / V
end

function dijkstra_edges(net::Network, src::Int, dst::Int,
                        w::Vector{Float64}, banned::Union{Nothing,BitVector})
    dist = fill(Inf, net.n)
    prev = fill(0, net.n)
    dist[src] = 0.0
    heap = Tuple{Float64,Int}[(0.0, src)]
    function hpush!(h, x)
        push!(h, x); i = length(h)
        while i > 1
            j = i >> 1
            h[j][1] <= h[i][1] && break
            h[i], h[j] = h[j], h[i]; i = j
        end
    end
    function hpop!(h)
        top = h[1]; h[1] = h[end]; pop!(h)
        i = 1; m = length(h)
        while true
            l = 2i; r = l + 1; s = i
            l <= m && h[l][1] < h[s][1] && (s = l)
            r <= m && h[r][1] < h[s][1] && (s = r)
            s == i && break
            h[i], h[s] = h[s], h[i]; i = s
        end
        return top
    end
    while !isempty(heap)
        du, u = hpop!(heap)
        du > dist[u] && continue
        u == dst && break
        for e in net.out[u]
            banned !== nothing && banned[e] && continue
            v = net.edst[e]
            if du + w[e] < dist[v]
                dist[v] = du + w[e]; prev[v] = e
                hpush!(heap, (dist[v], v))
            end
        end
    end
    isinf(dist[dst]) && return Int[], Inf
    path = Int[]; u = dst
    while u != src
        e = prev[u]; push!(path, e); u = net.esrc[e]
    end
    return reverse!(path), dist[dst]
end

function centre_edges(net::Network, p::Params, radius::Float64)
    if p.centre_mode == :radius
        cx = mean(first.(net.xy)); cy = mean(last.(net.xy))
        return BitVector([hypot((net.xy[net.esrc[e]][1] + net.xy[net.edst[e]][1]) / 2 - cx,
                                (net.xy[net.esrc[e]][2] + net.xy[net.edst[e]][2]) / 2 - cy) <= radius
                          for e in eachindex(net.esrc)])
    end
    w0  = net.elen ./ p.vmax
    use = zeros(Int, length(net.esrc))
    for s in 1:net.n, t in 1:net.n
        s == t && continue
        path, _ = dijkstra_edges(net, s, t, w0, nothing)
        use[path] .+= 1
    end
    C = falses(length(net.esrc))
    C[partialsortperm(use, 1:p.centre_k; rev = true)] .= true
    return C
end

function centre_nodes(net::Network, C::BitVector)
    S = falses(net.n)
    S[net.esrc[C]] .= true
    S[net.edst[C]] .= true
    return S
end

function peripheral_nodes(net::Network, p::Params)
    cx = mean(first.(net.xy)); cy = mean(last.(net.xy))
    return [v for v in 1:net.n if hypot(net.xy[v][1] - cx, net.xy[v][2] - cy) > p.periphery_radius]
end

function sample_population(net::Network, p::Params, rng::AbstractRNG)
    peri = peripheral_nodes(net, p)
    ods = Tuple{Int,Int}[]
    while length(ods) < p.K
        a, b = length(peri) > 1 && rand(rng) < p.p_through ? (rand(rng, peri), rand(rng, peri)) :
                                                              (rand(rng, 1:net.n), rand(rng, 1:net.n))
        a != b && push!(ods, (a, b))
    end
    vot = [rand(rng) < p.p_high ? p.vot_high : 1.0 for _ in 1:p.K]
    return ods, vot
end

function od_exposure_table(p::Params)
    net = load_network(p)
    ods, _ = sample_population(net, p, MersenneTwister(p.seed + 1))
    println("radius | central nodes | OD both outside")
    for r in p.centre_radii
        Cn = centre_nodes(net, centre_edges(net, p, r))
        ext = count(((a, b),) -> !Cn[a] && !Cn[b], ods) / length(ods)
        @printf("%6.0f | %6d / %-5d | %6.1f%%\n", r, count(Cn), net.n, 100ext)
    end
end

function assign(net::Network, p::Params, C::BitVector, phi::Float64,
                ods::Vector{Tuple{Int,Int}}, vot::Vector{Float64})
    m = length(net.esrc)
    K = length(ods)
    load = zeros(m)
    w = [edge_time(net, p, e, 0.0) for e in 1:m]
    routes  = Vector{Vector{Int}}(undef, K)
    t_ant   = zeros(K)
    fee_pay = falses(K)
    faced   = falses(K)
    captive = falses(K)

    for (k, (a, b)) in enumerate(ods)
        route, t = dijkstra_edges(net, a, b, w, nothing)
        if any(C[route])
            faced[k] = true
            pa, ta = dijkstra_edges(net, a, b, w, C)
            captive[k] = isinf(ta)
            if vot[k] * ta <= vot[k] * t + phi
                route, t = pa, ta
            else
                fee_pay[k] = true
            end
        end
        routes[k] = route; t_ant[k] = t
        for e in route
            load[e] += 1.0
            w[e] = edge_time(net, p, e, load[e])
        end
    end

    wf = [edge_time(net, p, e, load[e]) for e in 1:m]
    t_post = [sum(wf[r]) for r in routes]
    hi = vot .> 1.0
    deciding = faced .& .!captive

    return (t_ant          = mean(t_ant),
            t_post         = mean(t_post),
            sc_post        = mean(vot .* t_post),
            share_cross    = mean(fee_pay),
            cross_hi       = mean(fee_pay[hi]),
            cross_lo       = mean(fee_pay[.!hi]),
            t_post_hi      = mean(t_post[hi]),
            t_post_lo      = mean(t_post[.!hi]),
            share_faced    = mean(faced),
            share_captive  = mean(captive),
            share_deciding = mean(deciding),
            divert_rate    = mean(.!fee_pay[deciding]),
            revenue        = phi * count(fee_pay),
            mean_cload     = mean(load[C] ./ net.ecap[C]),
            mean_oload     = mean(load[.!C] ./ net.ecap[.!C]),
            load           = load,
            t_agents       = t_post)
end

function run_experiment(p::Params)
    net = load_network(p)
    Cs = Dict(r => centre_edges(net, p, r) for r in p.centre_radii)
    rows = NamedTuple[]
    for rep in 1:p.reps
        ods, vot = sample_population(net, p, MersenneTwister(p.seed + rep))
        for r in p.centre_radii, phi in p.fees
            push!(rows, (radius = r, phi = phi, rep = rep, assign(net, p, Cs[r], phi, ods, vot)...))
        end
    end

    println("radius |  fee | social cost | vs no fee | paying high/low | centre load")
    for r in p.centre_radii
        base = mean(row.sc_post for row in rows if row.radius == r && row.phi == 0.0)
        for phi in p.fees
            sub = [row for row in rows if row.radius == r && row.phi == phi]
            sc  = mean(row.sc_post for row in sub)
            @printf("%6.0f | %4.0f | %11.1f | %+8.2f%% | %6.1f%% / %5.1f%% | %.2f\n",
                    r, phi, sc, 100 * (sc - base) / base,
                    100mean(row.cross_hi for row in sub), 100mean(row.cross_lo for row in sub),
                    mean(row.mean_cload for row in sub))
        end
    end
    return rows
end