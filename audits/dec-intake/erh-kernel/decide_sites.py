"""List every `decide` / `native_decide` / `decide +kernel` / `Nat.decEq` / `rfl`-with-power line
in the closure (comment-stripped), with 1 line of context.  usage: decide_sites.py root list out"""
import sys,re,os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from inventory_strip import strip
root,lst,out=sys.argv[1:4]
P=re.compile(r'(?<![\w.])(decide|native_decide|Nat\.decEq|Nat\.decLe|Nat\.ble|Nat\.beq|ofReduceBool|reduceBool)\b')
o=[]
for f in open(lst):
    f=f.strip(); L=strip(open(os.path.join(root,f),encoding='utf-8').read()).split('\n')
    for i,l in enumerate(L):
        if P.search(l): o.append(f"{f}:{i+1}\t{l.strip()[:230]}")
open(out,'w').write('\n'.join(o)+'\n'); print(len(o))
