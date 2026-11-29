import json, sys
for l in sys.stdin:
    o = json.loads(l); print("==", o["file"], "samples", o["n_samples"], "Mb_end", o["Mb_end"], "stop", o["stop"])
    for k in ("clusters", "segments"):
        print(" ", k, o[k]["counts"], "fast", o[k]["moving_speeds"], "edge wmax", o[k]["edge_wmax"])
        for t in o[k]["stationary"]: print("    ", {x: t[x] for x in ("first", "last", "lo0", "hi0", "lo1", "hi1", "wmax", "still_rows", "v_lo", "v_hi")})
