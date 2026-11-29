import json,sys
for ph in sys.argv[1] if len(sys.argv)>1 else "RL":
    rows=[json.loads(l) for l in open(f"out_band_{ph}.jsonl")]
    tot=rows[-1]; rows=[r for r in rows if "band" in r]
    W=sorted({w for r in rows for w,_,_ in r["band"]})
    print(ph, tot, "classes", len(rows))
    wstar=0; ok=True
    for w in W:
        hs=[h for r in rows for ww,c,h in r["band"] if ww==w]
        cs=sum(c for r in rows for ww,c,h in r["band"] if ww==w)
        nh=sum(h is not None and h>=0 for h in hs)
        hv=[h for h in hs if h is not None and h>=0]
        if nh==len(hs) and ok: wstar=w
        else: ok=False
        print(f" w={w:3d} heal {nh}/{len(hs)} contra {cs} maxheal {max(hv) if hv else None}")
    print(ph,"w*",wstar)
