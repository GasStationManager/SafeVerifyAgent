"""Big-number and tactic-site inventory over the ERH closure (comment-stripped source).
usage: python3 -I inventory.py <slice-root> <closure-list> <outdir>
Writes bignum.txt (numerals >= 20 digits, literal powers with exponent >= 64, every
exponentiation.threshold), tactics.txt (diag_bound / scl / generic_point / event_here /
it_suffices_eventually / decide / native_decide / norm_num / omega / rfl lines that
also carry a big number) and counts.txt."""
import sys,re,os,collections
root,clos,out=sys.argv[1],sys.argv[2],sys.argv[3]
def strip(s):
    o=[];i=0;d=0;n=len(s)
    while i<n:
        if s.startswith('/-',i): d+=1;i+=2;continue
        if d and s.startswith('-/',i): d-=1;i+=2;continue
        if d:
            if s[i]=='\n': o.append('\n')
            i+=1;continue
        if s.startswith('--',i):
            j=s.find('\n',i); i=n if j<0 else j; continue
        if s[i]=='"':
            j=i+1
            while j<n and s[j]!='"': j+=2 if s[j]=='\\' else 1
            o.append('""'); i=j+1; continue
        o.append(s[i]); i+=1
    return ''.join(o)
files=[l.strip() for l in open(clos) if l.strip()]
BIG=re.compile(r'(?<![\w.])\d{20,}(?![\w])')
POW=re.compile(r'\^\s*\(?\s*(\d+)(?![\w.])')
THR=re.compile(r'exponentiation\.threshold\s+(\d+)')
TAC={k:re.compile(p) for k,p in {
 'diag_bound':r'(?<![\w.])diag_bound\b','scl':r'(?<![\w.])scl\b','generic_point':r'(?<![\w.])generic_point\b',
 'event_here':r'(?<![\w.])event_here\b','it_suffices_eventually':r'(?<![\w.])it_suffices_eventually\b',
 'decide':r'(?<![\w.])decide\b','native_decide':r'native_decide','norm_num':r'(?<![\w.])norm_num\b',
 'omega':r'(?<![\w.])omega\b','rfl':r'(?<![\w.])rfl\b','simp_decide':r'decide\s*:=\s*true'}.items()}
cnt=collections.Counter(); filecnt=collections.defaultdict(collections.Counter)
big=[];tac=[]
for f in files:
    p=f if os.path.isabs(f) else os.path.join(root,f)
    rel=os.path.relpath(p,root)
    s=strip(open(p,encoding='utf-8',errors='replace').read())
    for ln,line in enumerate(s.split('\n'),1):
        tags=[]
        for m in BIG.finditer(line): tags.append('lit%d'%len(m.group()))
        for m in POW.finditer(line):
            if int(m.group(1))>=64: tags.append('pow^'+m.group(1))
        for m in THR.finditer(line): tags.append('threshold='+m.group(1))
        for k,r in TAC.items():
            if r.search(line): cnt[k]+=1; filecnt[k][rel]+=1
        if tags:
            big.append(f"{rel}:{ln}: [{','.join(tags)}] {line.strip()[:220]}")
            for k,r in TAC.items():
                if k not in('diag_bound','scl','generic_point','event_here','it_suffices_eventually') and r.search(line):
                    tac.append(f"{rel}:{ln}: [{k}] {line.strip()[:220]}")
os.makedirs(out,exist_ok=True)
open(os.path.join(out,'bignum.txt'),'w').write('\n'.join(big)+'\n')
open(os.path.join(out,'tactic-on-bignum-line.txt'),'w').write('\n'.join(tac)+'\n')
with open(os.path.join(out,'counts.txt'),'w') as o:
    o.write('files %d\n'%len(files))
    for k in TAC: o.write(f"{k} {cnt[k]} lines in {len(filecnt[k])} files\n")
    for k in ('diag_bound','scl','generic_point','event_here','it_suffices_eventually','decide','native_decide','simp_decide'):
        for f,c in sorted(filecnt[k].items()): o.write(f"  {k} {c} {f}\n")
print(open(os.path.join(out,'counts.txt')).read()[:3000]); print('bignum lines',len(big))
