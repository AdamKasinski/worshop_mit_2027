using Downloads
using OpenStreetMapX
using DataFrames
using CSV
using HTTP
using JSON
using EzXML
using Statistics

""" 
Retrieves the area defined by the outermost vertices of the specified city.

- 'city'::String: The name of the city for which to download the boundary.
- 'admin_level'::String: The administrative level of the area being searched.
- 'dir'::String
"""
function download_city_with_bounds(city::String; dir::String=".")
    
    if isfile(string(dir,"/","$city.osm"))
        return "The file is already downloaded"
    end
    bounds = get_city_bounds(city;dir=dir)
    min_lon = bounds["minlon"]
    max_lon = bounds["maxlon"]
    min_lat = bounds["minlat"]
    max_lat = bounds["maxlat"]
    bbox = "$min_lon,$min_lat,$max_lon,$max_lat"
    hdr  = ["User-Agent" => "julia_urban_mobility/1.0 (research)", "Accept" => "*/*"]
    f = nothing
    for url in ("https://api.openstreetmap.org/api/0.6/map?bbox=$bbox",
                "https://overpass-api.de/api/map?bbox=$bbox",
                "https://overpass.kumi.systems/api/map?bbox=$bbox")
        try
            tmp = Downloads.download(url; headers = hdr)
            if filesize(tmp) > 10_000 && occursin("<way", read(tmp, String))
                f = tmp
                break
            end
            @warn "empty or invalid response, trying next server" url bytes = filesize(tmp)
        catch err
            @warn "download failed, trying next server" url exception = err
        end
    end
    f === nothing && error("all servers failed")
    mv(f, string(dir,"/","$city.osm"))
    return string(dir,"/","$city.osm")
end

function get_city_bounds(city_name::String; dir::String=".")
    if isfile(string(dir, "/", city_name, "_bounds.csv"))
        df = DataFrame(CSV.File(string(dir, "/", city_name, "_bounds.csv")))
        return Dict("maxlon" => df.maxlon[1],
                    "minlon" => df.minlon[1],
                    "maxlat" => df.maxlat[1],
                    "minlat" => df.minlat[1])
    end
    encoded_city_name = HTTP.escapeuri(city_name)
    query = "https://nominatim.openstreetmap.org/search?format=json&polygon_geojson=1&q=$encoded_city_name"
    response = HTTP.get(query)
    results = JSON.parse(String(response.body))

    for result in results
        if result["osm_type"] == "relation" && haskey(result, "boundingbox")
            bounds = Dict(
                "minlat" => parse(Float64, result["boundingbox"][1]),
                "maxlat" => parse(Float64, result["boundingbox"][2]),
                "minlon" => parse(Float64, result["boundingbox"][3]),
                "maxlon" => parse(Float64, result["boundingbox"][4])
            )
            CSV.write(string(dir, "/", city_name, "_bounds.csv"), DataFrame(bounds))
            return bounds
        end
    end
end


function get_local_city_name(city::String)
    encoded_city_name = HTTP.escapeuri(city)
    query = "https://nominatim.openstreetmap.org/search?format=json&q=$encoded_city_name&limit=1"
    response = HTTP.get(query)
    result = JSON.parse(String(response.body))
    return result#[1]["display_name"]

end



"""
Downloads an OSM file containing the boundaries of a specified city.

- 'city'::String: The name of the city for which the OSM file is downloaded.
- 'admin_level"::String
- 'dir'::String
"""
function download_boundaries_file(city::String;dir::String=".")

    if isfile(string(dir,"/",city,"_boundaries.osm"))
        return string(dir,"/",city,"_boundaries.osm")
    end
    osm_id = get_local_city_name(city)[1]["osm_id"]
    query = """
    [out:xml];
    relation($osm_id);
    out body;
    >;
    out skel qt;
    """
#    query = """
#        [out:xml];
#        area[name="$local_name"]->.searchArea;
#        (
#        relation(area.searchArea)["type"="boundary"]["boundary"="administrative"]["admin_level"~"[4|5|6|7|8]"]["osm_id"="$osm_id"];
#        );
#        out body;
#        >;
#        out skel qt;
#    """
    url="https://api.openstreetmap.org/api/0.6/relation/$osm_id/full"

    response = HTTP.get(url, ["User-Agent" => "julia_urban_mobility/1.0 (research)", "Accept" => "*/*"])

    if response.status == 200
        open(string(dir,"/",city,"_boundaries.osm"), "w") do file
            write(file, String(response.body))
        end
    else
        println("Failed to download $city boundaries data")
    end
    return string(dir,"/",city,"_boundaries.osm")
end

"""
Extracts city boundaries from an OSM file in ENU format.

- 'filename'::String: The name of the file containing the boundaries.
- 'dir'::String
"""
function extract_points_ENU(filename::String,centre;dir::String=".")
    file = string(dir,"/",filename)
    osm_file = readxml(file)
    #jako posrednich struktur uzywac ramek danych ze wzgledu na latwosc tesotwania
    nodes = DataFrame((;id=parse(Int, node["id"]), lat=parse(Float64, node["lat"]),
                    lon=parse(Float64, node["lon"] ))  for node in findall("//node", osm_file))
    #punkt referencyjny dla mapy, potem zrobic jako tez mozliwy parametr
    reflla = centre
    idtoENU = Dict{Int,ENU}(nodes.id .=> ENU.(LLA.(nodes.lat,nodes.lon,0.0),Ref(reflla)))

    ways_refs = Dict{Int, Vector{Int}}()
    # find all tags <way ...>...</way>
    for way in findall("//way", osm_file)
        id = parse(Int, way["id"])
        ways_refs[id] = [parse(Int, nd["ref"]) for nd in findall("nd",way)]
    end

    relas = findall("//relation[tag[@k='boundary' and @v='administrative']]", osm_file)
    isempty(relas) && (relas = findall("//relation", osm_file))
    rela = relas[1]

    # find all tags member in the rela with <member type="way" role="outer"/>
    res = DataFrame()
    adminname = findall("tag[@k='name']", rela)[1]["v"]
    a = 1
    for member in findall("member[@type='way' and @role='outer']", rela)
        wayid = parse(Int, member["ref"])
        nodes = ways_refs[wayid]
        x_vals = getX.(getindex.(Ref(idtoENU),nodes))
        y_vals = getY.(getindex.(Ref(idtoENU),nodes))
        if a > 1
            first_point = (x_vals[1], y_vals[1])
            last_point = (x_vals[end],y_vals[end])
            last_added_point = (res.x[end],res.y[end])
            rev = argmin(
                [abs(last_point[1]-last_added_point[1])+
                abs(last_point[2]-last_added_point[2]),
                abs(first_point[1]-last_added_point[1])+
                abs(first_point[2]-last_added_point[2])])
            if rev == 1
                x_vals = reverse(x_vals)
                y_vals = reverse(y_vals)
            end
        end
        a+=1
        append!(res,DataFrame(adminname=adminname, wayid=wayid, nodes=nodes, 
                x=x_vals,y=y_vals))
    end
    res
end

"""
- 'boundaries_file'::String,
- 'dir'::String
"""
function get_city_centre(boundaries_file::String;dir::String=".")
    osm_file_path = string(dir,"/",boundaries_file)
    osm_file = readxml(osm_file_path)
    if findfirst("//relation/member[@type='node' and @role='admin_centre']",osm_file) !== nothing
        centre_ref = findfirst("//relation/member[@type='node' and @role='admin_centre']",osm_file)["ref"]
    else
        centre_ref = findfirst("//relation/member[@type='node' and @role='label']", osm_file)["ref"]
    end
    centre_node = findfirst("//node[@id='$centre_ref']",osm_file)
    lat = parse(Float64, centre_node["lat"])
    lon = parse(Float64, centre_node["lon"])
    return LLA(lat,lon,0)
end