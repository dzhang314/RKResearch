from hashlib import sha256
from itertools import combinations, permutations
from math import prod
from pathlib import Path
import sys

prior = Path(sys.argv[1])
source = prior.read_bytes()
assert sha256(source).hexdigest() == "d52dccd7f354e74bb6436f414079b149c7b45d3ce36ad1b4896840353e9d760d"
sys.argv = [str(prior), *sys.argv[2:]]
prior_globals = {"__name__": "__main__", "__file__": str(prior)}
exec(compile(source, str(prior), "exec"), prior_globals)
reduction_globals = prior_globals["ns"]
repeat = reduction_globals["repeat"]
split = reduction_globals["ns"]["split"]
ev, densities, al = (repeat[k] for k in ("ev","densities","al"))


def affine(a,c,u,t,b):
    Q,f,g = densities(a,c)
    l1,l2 = al(a,c,Q,f),al(a,c,Q,g)
    F = lambda y: (ev(f,y)-l1(y)*ev(Q,y))%p
    G = lambda y: (ev(g,y)-l2(y)*ev(Q,y))%p
    def D(y):
        R = y*(a-u)*(a-t)+(y-a)*u*t
        return R*(G(b)*F(y)-F(b)*G(y))*inv(y*(y-a)**2*(y-c))%p
    x,y = (t-b)*D(u),(b-u)*D(t)
    return (x*t+y*u)%p,(-x-y)%p


def proper_roles(roots):
    return (r for r in permutations(roots) if r[2] < r[3])


p=113
repeat["p"]=p
inv=lambda x:pow(x%p,-1,p)
roots=split(p,[7,21,57,93,107])
vv=[[],[]]
for role in proper_roles(roots):
    A,B=affine(*role)
    assert B and (A+B)%p
    vv[0].append(B)
    vv[1].append((A+B)%p)
clock_products=[prod(x)%p for x in vv]
assert list(map(len,vv))==[60,60]
print("repeat-ten clock",p,60,clock_products)

p=239
repeat["p"]=p
roots=split(p,[61,99,120,141,179])


def sroot(a,c,u,t,b):
    A,B=affine(a,c,u,t,b)
    return -A*inv(B)%p


def leg6(y):
    x=2*y-1
    return (231*x**6-315*x**4+105*x*x-5)*inv(16)%p


def M(y,a):
    return y*y*(6*y*y-15*a*y+10*a*a)%p  # 120 times actual M


def poly(hull):
    z=[1]
    for v in hull:
        f=[0]*(len(z)+1)
        for i,k in enumerate(z):
            f[i]-=v*k
            f[i+1]+=k
        z=[a%p for a in f]
    return z


def integral(f,b,mark=0):
    return sum(k*pow(b,i+1+mark,p)*inv(i+1+mark)
               for i,k in enumerate(f))%p


def det(m):
    if len(m)==1:
        return m[0][0]
    return sum((-1)**j*v*det([r[:j]+r[j+1:] for r in m[1:]])
               for j,v in enumerate(m[0]))%p


def omitted(a,c,u,t,b,qrole):
    s=sroot(a,c,u,t,b)
    sf,pf=1-s,1-b
    Era,Erc=(1-a)*leg6(a),(1-c)*leg6(c)
    mn,mns=(1-a)*(1-c),2-a-c
    h=poly([0,1-u,1-t,pf])
    I0,I1=integral(h,pf),integral(h,pf,1)
    def early(x):
        z=2*(x if qrole=="b" else 1-qrole)
        return ((I1-mns*I0)*z*x+mn*(I0*(z+x)-I1))%p
    def pool(x):
        z=2*(x if qrole=="b" else 1-qrole)
        return (M(c,a)*Era*prod(w+c-1 for w in (z,x,sf))
                -M(a,a)*Erc*prod(w+a-1 for w in (z,x,sf)))%p
    def coeff(f):
        o=f(0)
        return [((f(1)+f(-1))*inv(2)-o)%p,(f(1)-f(-1))*inv(2)%p,o]
    E,Z=coeff(early),coeff(pool)
    if qrole!="b":
        assert E[0]==Z[0]==0
        return det([E[1:],Z[1:]])
    return det([E+[0],[0]+E,Z+[0],[0]+Z])


values=[[],[]]
for a,c,u,t,b in proper_roles(roots):
    for q in (u,t,b,"b"):
        v=omitted(a,c,u,t,b,q)
        assert v
        values[int(q=="b")].append(v)
assert [len(v) for v in values]==[180,60]
assert [prod(v)%p for v in values]==[130,67]
print("repeat-ten omitted-origin",p,[180,60],[130,67])


def zproper(a,c,u,t,b,e):
    return integral(poly([0,(1-e)*inv(2),1-b,1-u,1-t]),1-b)


def simple_off(a,c,u,t,b,q):
    return integral(poly([0,2*(1-q),1-b,1-u,1-t]),1-b)


def exceptional(a,c,u,t,b,e,q):
    s=sroot(a,c,u,t,b)
    zf,ef,pf=2*(1-q),1-e,1-b
    r=c if e==a else a
    G=poly([0,*(1-y for y in (a,c,u,t,b) if y!=e)])
    I,Ge=integral(G,pf),ev(G,ef)
    other=[0,zf,1-b,1-u,1-t]
    Te=integral(poly(other),pf)*inv(prod(ef-v for v in other))%p
    rh=(a,c,u,t,b,1,1-zf,s)
    if len(set(y%p for y in rh))!=8:
        return 0
    def der(x):
        return prod(x-y for y in rh if y!=x)%p
    def BM(y):
        return y*inv(42*leg6(y)**2)*M(y,a)%p
    return (BM(e)*der(e)*(Te*Ge-I)+BM(r)*I*der(r))%p


values=[[],[],[]]
fallback=[0]*3
for a,c,u,t,b in proper_roles(roots):
    for kind,args,fn in (
        (0,[(v,) for v in (b,u,t)],zproper),
        (1,[(q,) for q in (b,u,t)],simple_off),
        (2,[(e,q) for e in (a,c) for q in (e,b,u,t)],exceptional),
    ):
        for tail in args:
            role=a,c,u,t,b,*tail
            try:
                v=fn(*role)
            except ValueError:
                v=0
            if not v:
                v=fn(*((1-x)%p for x in role))
                assert v
                fallback[kind]+=1
            values[kind].append(v)
counts=[len(v) for v in values]
products=[prod(v)%p for v in values]
assert (counts,products,fallback)==([180,180,480],[200,98,54],[0,2,8])
print("repeat-ten proper",p,counts,products,fallback)
