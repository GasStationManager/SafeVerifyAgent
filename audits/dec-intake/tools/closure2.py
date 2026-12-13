import sys,re,os,collections
root=sys.argv[1]; seeds=sys.argv[2:]
imp=re.compile(r'^\s*(?:public\s+|private\s+|meta\s+)*import\s+(?:all\s+)?([^\s]+)',re.M)
seen={}; ext=collections.Counter(); q=list(seeds); missing=set()
while q:
    m=q.pop()
    if m in seen: continue
    p=os.path.join(root,m.replace('.','/')+'.lean')
    if not os.path.isfile(p):
        if m.split('.')[0] in('OAI','ComparatorChallenges','HodgeConjecture'): missing.add(m)
        ext[m.split('.')[0]]+=1; seen[m]=None; continue
    s=open(p,encoding='utf-8',errors='replace').read()
    # strip block comments crudely
    s2=re.sub(r'/-.*?-/','',s,flags=re.S)
    deps=imp.findall(s2); seen[m]=(p,s.count('\n'),deps); q.extend(deps)
proj=[(m,v) for m,v in seen.items() if v]
print('project modules',len(proj),'lines',sum(v[1] for _,v in proj))
print('external roots',dict(ext)); print('missing',sorted(missing)[:10])
exts=sorted(m for m,v in seen.items() if v is None)
open('closure_modules.txt','w').write('\n'.join(sorted(m for m,_ in proj)))
open('closure_files.txt','w').write('\n'.join(sorted(v[0] for _,v in proj)))
open('closure_external.txt','w').write('\n'.join(exts))
top=collections.Counter('.'.join(m.split('.')[:3]) for m,_ in proj)
for k,c in top.most_common(25): print(c,k)
