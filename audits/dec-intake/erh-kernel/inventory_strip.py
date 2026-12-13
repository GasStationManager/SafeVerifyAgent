"""Comment/string stripper shared by the erh-kernel tools."""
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
