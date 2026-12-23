using Plots
using Graphs
using NearestNeighbors
using Statistics
using OpenStreetMapX

function ways_xy(parsed, ways, center)
    xs = Float64[]; ys = Float64[]
    for w in ways
        for nd in w.nodes
            haskey(parsed.nodes, nd) || continue
            e = ENU(parsed.nodes[nd], center)
            push!(xs, e.east); push!(ys, e.north)
        end
        push!(xs, NaN); push!(ys, NaN)
    end
    return xs, ys
end

const WAY_CATEGORIES = ["other (parks, water, ...)", "buildings",
                        "other highways (foot, cycle, service)", "roads for cars"]

function way_category(w, road_types)
    hw = get(w.tags, "highway", "")
    hw in road_types && return WAY_CATEGORIES[4]
    hw != ""         && return WAY_CATEGORIES[3]
    haskey(w.tags, "building") && return WAY_CATEGORIES[2]
    return WAY_CATEGORIES[1]
end

function plot_osm_layers(parsed, center, road_types; title = "Content of the OSM extract")
    colors = [:lightgreen, :tan, :steelblue, :black]
    widths = [0.5, 0.5, 0.8, 1.6]
    plt = plot(; aspect_ratio = :equal, xlabel = "east [m]", ylabel = "north [m]",
               legend = :outerbottom, title = title, size = (800, 850))
    for (c, col, lw) in zip(WAY_CATEGORIES, colors, widths)
        ws = [w for w in parsed.ways if way_category(w, road_types) == c]
        xs, ys = ways_xy(parsed, ws, center)
        plot!(plt, xs, ys; color = col, lw = lw, label = "$c ($(length(ws)) ways)")
    end
    return plt
end

function plot_highway_counts(parsed, road_types; top = 15)
    cnt = Dict{String,Int}()
    for w in parsed.ways
        hw = get(w.tags, "highway", "")
        hw == "" && continue
        cnt[hw] = get(cnt, hw, 0) + 1
    end
    ks = sort(collect(keys(cnt)); by = k -> -cnt[k])[1:min(top, length(cnt))]
    cols = [k in road_types ? :black : :steelblue for k in ks]
    bar(ks, [cnt[k] for k in ks]; color = cols, legend = false, xrotation = 45,
        ylabel = "number of ways", title = "OSM highway tags (black: included)",
        size = (900, 450), bottom_margin = 10Plots.mm)
end

function bounds_rectangle(bounds, center)
    lo = ENU(LLA(bounds["minlat"], bounds["minlon"], 0.0), center)
    hi = ENU(LLA(bounds["maxlat"], bounds["maxlon"], 0.0), center)
    return [lo.east, hi.east, hi.east, lo.east, lo.east],
           [lo.north, lo.north, hi.north, hi.north, lo.north]
end

zoom(c, half) = (xlims = (c[1] - half, c[1] + half), ylims = (c[2] - half, c[2] + half))

function plot_graph(g, coord; title = "", lims = nothing, arrows = false, nodes = true,
                    highlight = Set{Int}(), size = (800, 800))
    plt = plot(; aspect_ratio = :equal, legend = :outerbottom, title = title,
               xlabel = "east [m]", ylabel = "north [m]", size = size)
    two = (Float64[], Float64[]); one = (Float64[], Float64[]); red = (Float64[], Float64[])
    ox = Float64[]; oy = Float64[]; dx = Float64[]; dy = Float64[]
    n_two = 0; n_one = 0
    for e in edges(g)
        u, v = src(e), dst(e)
        a, b = coord[u], coord[v]
        if u in highlight || v in highlight
            push!(red[1], a.east, b.east, NaN); push!(red[2], a.north, b.north, NaN)
        elseif has_edge(g, v, u)
            u < v || continue
            push!(two[1], a.east, b.east, NaN); push!(two[2], a.north, b.north, NaN)
            n_two += 1
        else
            push!(one[1], a.east, b.east, NaN); push!(one[2], a.north, b.north, NaN)
            L = hypot(b.east - a.east, b.north - a.north)
            f = min(0.5, 6.0 / max(L, 1.0))
            push!(ox, a.east + (0.5 - f) * (b.east - a.east)); push!(oy, a.north + (0.5 - f) * (b.north - a.north))
            push!(dx, 2f * (b.east - a.east)); push!(dy, 2f * (b.north - a.north))
            n_one += 1
        end
    end
    plot!(plt, two...; color = :navy, lw = 1.5, label = "two-way ($n_two)")
    plot!(plt, one...; color = :darkorange, lw = 1.2, label = "one-way ($n_one)")
    arrows && !isempty(ox) && quiver!(plt, ox, oy; quiver = (dx, dy), color = :darkorange, lw = 1.2, label = "")
    isempty(red[1]) || plot!(plt, red...; color = :red, lw = 2, label = "removed")
    if nodes
        vs = collect(vertices(g))
        scatter!(plt, [coord[v].east for v in vs], [coord[v].north for v in vs];
                 ms = 2.5, color = :white, markerstrokecolor = :black, label = "node ($(nv(g)))")
    end
    lims === nothing || plot!(plt; xlims = lims.xlims, ylims = lims.ylims)
    return plt
end

function nice_spot(coord; radius = 25.0)
    ids = collect(keys(coord))
    P = reduce(hcat, [[coord[i].east, coord[i].north] for i in ids])
    near = length.(inrange(KDTree(P), P, radius))
    cand = findall(==(4), near)
    isempty(cand) && (cand = findall(>=(3), near))
    i = cand[argmin([hypot(P[1, j], P[2, j]) for j in cand])]
    return (P[1, i], P[2, i])
end

undirected_degree(g) = [length(union(inneighbors(g, v), outneighbors(g, v))) for v in vertices(g)]

function street_lengths(g, coord)
    seen = Set{Tuple{Int,Int}}()
    L = Float64[]
    for e in edges(g)
        key = (min(src(e), dst(e)), max(src(e), dst(e)))
        key in seen && continue
        push!(seen, key)
        a, b = coord[src(e)], coord[dst(e)]
        push!(L, hypot(a.east - b.east, a.north - b.north))
    end
    return L
end

function outside_largest_scc(g)
    comps = strongly_connected_components(g)
    largest = Set(comps[argmax(length.(comps))])
    return Set(v for v in vertices(g) if !(v in largest))
end

function plot_speed_curve(p; cap = 100.0)
    loads = 0:0.5:2cap
    V = [l / cap > 1 ? p.vmin / max(l - cap, 1.0)^(1/8) : p.vmax - (l / cap) * (p.vmax - p.vmin)
         for l in loads]
    plot(loads ./ cap, V .* 3.6; lw = 3, legend = false, xlabel = "cars on the road / capacity",
         ylabel = "speed [km/h]", title = "Speed-load relation", ylims = (0, 55))
end

function plot_edges(net, val, grad; title = "", lw = v -> 1 + 4v, size = (700, 700))
    plt = plot(; aspect_ratio = :equal, legend = false, axis = false, grid = false,
               title = title, size = size)
    for e in sortperm(val)
        a, b = net.xy[net.esrc[e]], net.xy[net.edst[e]]
        plot!(plt, [a[1], b[1]], [a[2], b[2]]; color = grad[val[e]], lw = lw(val[e]), label = "")
    end
    return plt
end

plot_load(net, load; title = "") =
    plot_edges(net, min.(load ./ net.ecap, 1.0), cgrad(:YlOrRd); title = title)

function plot_load_diff(net, load_base, load_new; title = "Change in load (red: increase, blue: decrease)")
    Δ = load_new .- load_base
    s = (Δ ./ max(maximum(abs, Δ), 1.0) .+ 1) ./ 2
    plot_edges(net, s, cgrad(:RdBu; rev = true); title = title, lw = v -> 0.5 + 8abs(v - 0.5))
end

plot_cordon(net, C; title = "") =
    plot_edges(net, Float64.(C), cgrad([:gray75, :crimson]); title = title, lw = v -> 1 + 2v)

function route_xy(net, path)
    isempty(path) && return Float64[], Float64[]
    xs = [net.xy[net.esrc[path[1]]][1]; [net.xy[net.edst[e]][1] for e in path]]
    ys = [net.xy[net.esrc[path[1]]][2]; [net.xy[net.edst[e]][2] for e in path]]
    return xs, ys
end

function most_changed_route(net, p, ods, load; n = 300)
    m  = length(net.esrc)
    w0 = [edge_time(net, p, e, 0.0) for e in 1:m]
    wf = [edge_time(net, p, e, load[e]) for e in 1:m]
    best = nothing; best_diff = -1
    for (a, b) in ods[1:min(n, length(ods))]
        p0, _ = dijkstra_edges(net, a, b, w0, nothing)
        pf, _ = dijkstra_edges(net, a, b, wf, nothing)
        d = length(symdiff(Set(p0), Set(pf)))
        if d > best_diff
            best_diff = d
            best = ((a, b), p0, pf)
        end
    end
    (a, b), p0, pf = best
    t = (empty_city = sum(w0[e] for e in p0), p0_in_traffic = sum(wf[e] for e in p0),
         new_route_in_traffic = sum(wf[e] for e in pf))
    return (a, b), p0, pf, t
end