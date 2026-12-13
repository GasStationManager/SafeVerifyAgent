import random,math
def f(a,b,c):
    A,B,C=max(a,0),max(b,0),max(c,0)
    x=max(A,B,C); z=min(A,B,C); y=A+B+C-x-z
    if x*y*z==0: return x+y
    return x+y+max((x+y)*z-x*y,0)**2/(4*x*y*z)
random.seed(1); worst=0; bad=None; mono=0
for _ in range(2000000):
    p=[random.uniform(0,3) for _ in range(3)]; q=[random.uniform(0,3) for _ in range(3)]
    s=[u+v for u,v in zip(p,q)]
    d=f(*s)-f(*p)-f(*q)          # subadditivity: must be <= 0
    if d>worst: worst=d; bad=(p,q)
    r=[u+random.uniform(0,1)*(random.random()<.5) for u in p]
    if f(*r)<f(*p)-1e-12: mono+=1
print('max subadditivity violation',worst,bad); print('monotonicity violations',mono)
print('f(1,1,1)',f(1,1,1),'f(1,1,2)',f(1,1,2),'f(1,1,.5)',f(1,1,.5),'f(1,1,.3214)',f(1,1,.3214),'f(1,2,2)',f(1,2,2))
# lower bounds: pairwise loads and (a+b+c)*2/3 ; upper: naive, and known omega bounds
print(min(f(*[random.uniform(0,3) for _ in range(3)])-0 for _ in range(10)))
