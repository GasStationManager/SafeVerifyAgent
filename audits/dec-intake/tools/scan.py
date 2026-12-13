"""Trust-surface scan over a closure file list. Strips /- -/ block comments (nested) and -- line
comments, and string literals crudely. Error directions: may miss tokens inside weird quoting;
may report tokens in names (word-boundary matched, so `sorryFoo` is not `sorry`)."""
import sys,re,collections
TOK=['sorry','axiom','native_decide','unsafe','implemented_by','extern','opaque','run_cmd','#eval',
     'initialize','elab','macro','syntax','macro_rules','elab_rules','simproc','decide +kernel','set_option','debug.skipKernelTC','Lean.ofReduceBool','reduceBool','addDecl','@[csimp]']
def strip(s):
    out=[];i=0;d=0;n=len(s)
    while i<n:
        if s.startswith('/-',i): d+=1;i+=2;continue
        if d and s.startswith('-/',i): d-=1;i+=2;continue
        if d: 
            if s[i]=='\n': out.append('\n')
            i+=1;continue
        if s.startswith('--',i):
            j=s.find('\n',i); i=n if j<0 else j; continue
        if s[i]=='"':
            j=i+1
            while j<n and s[j]!='"':
                j+= 2 if s[j]=='\\' else 1
            out.append('""'); i=j+1; continue
        out.append(s[i]); i+=1
    return ''.join(out)
pats={t:re.compile(r'(?<![\w.])'+re.escape(t)+r'(?![\w])') for t in TOK}
files=[l.strip() for l in open(sys.argv[1]) if l.strip()]
root=sys.argv[2]
cnt=collections.Counter(); hits=[]
for f in files:
    s=strip(open(f,encoding='utf-8',errors='replace').read())
    for ln,line in enumerate(s.split('\n'),1):
        for t,p in pats.items():
            if p.search(line):
                cnt[t]+=1
                if t!='set_option': hits.append(f"{f.replace(root,'')}:{ln}: [{t}] {line.strip()[:160]}")
                else: hits.append(f"{f.replace(root,'')}:{ln}: [set_option] {line.strip()[:160]}")
print('files',len(files)); print(dict(cnt))
open(sys.argv[3],'w').write('\n'.join(hits)+'\n')
