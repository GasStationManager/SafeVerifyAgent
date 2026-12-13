"""List every code (comment/string-stripped) occurrence of the custom tactics.
usage: python3 -I sites.py <slice-root> <file-list> <out>"""
import sys,re,os,collections
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
root,lst,out=sys.argv[1:4]
from inventory_strip import strip
T=['diag_bound','scl','pulse_bound','generic_point','event_here','it_suffices_eventually']
pat={t:re.compile(r'(?<![\w.`])'+t+r'(?![\w])') for t in T}
c=collections.Counter();lines=[]
for f in open(lst):
    f=f.strip(); s=strip(open(os.path.join(root,f),encoding='utf-8').read())
    for ln,l in enumerate(s.split('\n'),1):
        for t,p in pat.items():
            k=len(p.findall(l))
            if k: c[t]+=k; lines.append(f"{t}\t{f}:{ln}\t{l.strip()[:200]}")
open(out,'w').write('\n'.join(lines)+'\n'); print(dict(c))
