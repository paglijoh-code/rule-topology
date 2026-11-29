#!/usr/bin/env python3
"""gen274.py WALL_ID [DEADLINE_S] : run the CURRENT m6/gen/fam generator (after fix fa4465c) on one wall, on a
scratch copy (it writes temp files next to itself), so nothing in the repo changes. Caps: CPU deadline+60 s,
1.5 GB resident (watchdog). Python + C only, no Lean. Prints the summary; the certificate stays in scratch."""
import os, shutil, signal, sys, resource, json
sys.dont_write_bytecode = True
H = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.abspath(os.path.join(H, "..", ".."))
wid = sys.argv[1]; dl = int(sys.argv[2]) if len(sys.argv) > 2 else 1400
import tempfile
S = os.environ.get("SCGEN", os.path.join(tempfile.gettempdir(), "gen274_" + wid))
shutil.rmtree(S, ignore_errors=True); fam = os.path.join(S, "m6", "gen", "fam"); os.makedirs(fam)
src = os.path.join(ROOT, "m6", "gen", "fam")
for f in os.listdir(src):
    if f.endswith(".py") or f == "rowgen3.c": shutil.copy(os.path.join(src, f), fam)
for d in ("m5a", "m5d"): os.symlink(os.path.join(ROOT, d), os.path.join(S, d))
resource.setrlimit(resource.RLIMIT_CPU, (dl + 60, dl + 65))
def usage():
    r = resource.getrusage(resource.RUSAGE_SELF); return r.ru_utime + r.ru_stime, r.ru_maxrss
def watch(*a):
    c, m = usage()
    if m > 1.5e9: print("STOP memory cap, cpu_s %.0f maxrss_MB %.0f" % (c, m / 1e6), flush=True); os._exit(3)
def xcpu(*a):
    c, m = usage(); print("STOP cpu cap, cpu_s %.0f maxrss_MB %.0f" % (c, m / 1e6), flush=True); os._exit(4)
signal.signal(signal.SIGALRM, watch); signal.setitimer(signal.ITIMER_REAL, 0.5, 0.5); signal.signal(signal.SIGXCPU, xcpu)
sys.path.insert(0, os.path.dirname(fam))
from fam import certify
rec, ids = certify.by_id()[wid]
summ, _ = certify.certify(rec, ids, os.path.join(S, "out"), deadline_s=dl)
c, m = usage()
print(json.dumps({k: v for k, v in summ.items() if k != "trace"}, default=str)); print(summ.get("trace", ""))
print("cpu_s %.0f maxrss_MB %.0f" % (c, m / 1e6))
