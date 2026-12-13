import sys,re,os
root=sys.argv[1]
pats={k:re.compile(v) for k,v in {
 'sorry':r'\bsorry\b','admit':r'\badmit\b','axiom':r'^\s*(private\s+|protected\s+)?axiom\b','native_decide':r'native_decide','decide+kernel':r'decide\s*\+kernel',
 'unsafe':r'\bunsafe\b','implemented_by':r'implemented_by','extern':r'@\[\s*extern|\bextern\b','opaque':r'\bopaque\b',
 'run_cmd':r'\brun_(cmd|elab|meta)\b','#eval':r'#eval','initialize':r'\binitialize\b','elab':r'^\s*(elab|elab_rules)\b',
 'macro':r'^\s*(macro|macro_rules)\b','syntax':r'^\s*syntax\b','set_option':r'\bset_option\b','instance':r'^\s*(@\[[^\]]*\]\s*)?(local\s+|scoped\s+)?instance\b',
 'Classical.choose/choice':r'\.choose\b|Classical\.choice'}.items()}
def strip(s):
    out=[];i=0;depth=0;n=len(s)
    while i<n:
        if s.startswith('/-',i): depth+=1;i+=2;continue
        if depth and s.startswith('-/',i): depth-=1;i+=2;continue
        if depth: out.append('\n' if s[i]=='\n' else ' ');i+=1;continue
        if s.startswith('--',i):
            j=s.find('\n',i); j=n if j<0 else j; out.append(' '*(j-i)); i=j; continue
        out.append(s[i]);i+=1
    return ''.join(out)
for dp,_,fs in os.walk(root):
  for f in sorted(fs):
    if not f.endswith('.lean'): continue
    p=os.path.join(dp,f); t=strip(open(p,encoding='utf-8').read())
    for ln,line in enumerate(t.split('\n'),1):
      for k,r in pats.items():
        if r.search(line): print(f"{k}\t{os.path.relpath(p,root)}:{ln}\t{line.strip()[:110]}")
