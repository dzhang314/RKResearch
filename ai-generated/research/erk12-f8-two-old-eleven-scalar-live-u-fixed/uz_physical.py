"""Independently reconstruct the old chronological rows on the real ξ=u algebraic mesh."""
from itertools import product,combinations
from math import prod
from uz_exact import exact_mesh,QA,ar,dot
from flint import arb

m,r,E,roots,_U,_S=exact_mesh()
c=m["c"];o,z=QA(1),QA(0)
mul,lp,nd,ev,ip,J,_=ar(QA)
p,s,u,t,tau=map(E,[c[k]for k in ("p","s","u","t","tau")])
a=roots[0]/p
ys=[o,s,u,t,r/p]
phys=[p*y for y in ys]+roots+[z,o]
assert all(abs(v-w)>QA(".0477")for v,w in combinations(phys,2))
assert all(0 not in v for v in [p,a,1-a,2*s-3*a,s,1-s,u,1-u,s-u,
                                1-p,1-p*s,1-p*u,1-p*t,1-r])
N=nd(phys)
def ck(x,y):
    d=x-y
    assert 0 in d and abs(d)<QA("1e-35"),d
ck(J(N),z)
g=[];b=[]
for i,y in enumerate(phys):
    L=nd(x for j,x in enumerate(phys)if i!=j)
    g.append(J(L));b.append(g[-1]/ev(L,y))
assert all(abs(x)>QA("1.24e-8")for x in b)
assert any(x<0 for x in b)and any(x>0 for x in b)
for k in range(12):ck(dot(b,[y**k for y in phys]),o/(k+1))
for v,w in zip(g,list(map(E,m["g"]))):ck(v,w)
ct=E(m["ct"]);Aone=E(m["A1"]);Axi=E(m["Axi"])
assert all(0 not in x for x in [ct,Aone,Axi])

DP,DS=E(c["dp"]),E(c["ds"])
B0,B1=g[0]*DP/(1-p),g[1]*DS/(1-p*s)
L0=E(c["L"](c["p"]/c["p"]));L1=E(c["L"](c["s"]))
def lin(x,y,v):return x*(v-s)/(1-s)+y*(v-1)/(s-1)
B=lambda y:lin(B0,B1,y)
L=lambda y:lin(L0,L1,y)
D0=lambda y:y*(y-1)
G0=lambda y:D0(y)*(y-s)
J0=lambda y:(1+s)*y**3/3-s*y*y/2-y**4/4
D=lambda y:(y*y/2-y**3/3)/8
sh=2*(s-a)/a
dd=[(1-p*y)*B(y)/q for y,q in zip(ys,g)]
cc=[L(y)*B(y)/q for y,q in zip(ys,g)]
pp=[x+4*a*sh*d for x,d in zip(cc,dd)]
ck(dd[2],z);ck(cc[2],z)
assert 0 not in dd[0]*cc[3]-dd[3]*cc[0]
assert 0 not in dd[0]*cc[1]-dd[1]*cc[0]

def solve(M,rhs):
    A=[list(row)+[v]for row,v in zip(M,rhs)]
    for i in range(len(A)):
        j=next(j for j in range(i,len(A))if 0 not in A[j][i])
        A[i],A[j]=A[j],A[i];v=A[i][i]
        A[i]=[x/v for x in A[i]]
        for j in range(len(A)):
            if j!=i:
                v=A[j][i]
                A[j]=[x-v*y for x,y in zip(A[j],A[i])]
    q=[row[-1]for row in A]
    for row,v in zip(M,rhs):ck(dot(row,q),v)
    return q

# Local actual chronology 0,a,p1,s,p2,u,t,r.
dirty=a*(3-2*s)/(2*(2*s-3*a));assert 0 not in dirty
k=(dirty+o/2)/a
A=(s*s/2-s**3/3)/(a*(1-a))
B1s=(s**3/3-a*s*s/2)/(1-a)
ep=(1-s)/(s*s)
Ap=(o/6+ep*D0(s))/(a*(1-a))
Bp=a*a*Ap/(2*dirty)
v1=[1-k,k];vs=[s-A-B1s,A,B1s]
vp=[1-Ap-Bp-ep,Ap,Bp,ep]
G=[[],[a],v1,vs,[2*v-w for v,w in zip(vp,v1+[z,z])]]
C=[z,a,o,o]
d=[z,-a*a/2,dirty,-dirty]
M=[[y**i for y in C]for i in range(3)]+[d]
vk=-8*D(u)/D0(s)
ck(J0(u)+vk*G0(s),z)
def actions(i,special=z):
    y=ys[i]
    return solve([[D0(s)/8,D0(u)/8],[G0(s),G0(u)]],
                [dd[i]-D(y)-special*D0(t)/8,
                 cc[i]-J0(y)-special*G0(t)])
ts=actions(3);rs=actions(4,ct)
assert all(0 not in v for v in [ep,vk,*ts,*rs,ct])
def insert(y,v,size):
    seen=[s,u,t][:len(v)]
    x=solve(M,[y**(j+1)/(j+1)-dot(v,[x**j for x in seen]) for j in range(3)] + [z])
    row=[z]*size
    for j,q in zip((0,1,2,4),x):row[j]=q
    for j,q in zip((3,5,6),v):row[j]=q
    return row
G.extend([insert(u,[vk],5),insert(t,ts,6),insert(r/p,rs+[ct],7)])
cl=[z,a,o,s,o,u,t,r/p]
assert all(len(row)==i for i,row in enumerate(G))
for row,y in zip(G,cl):ck(sum(row,z),y)
N0=len(cl)
def pool(v):return [(v[2]+v[4])/2,v[3],v[5],v[6],v[7]]
words={"":([o]*N0,[o])}
for n in range(1,5):
    for letters in product('LY',repeat=n):
        w="".join(letters)
        f,P=words[w[1:]]
        if w[0]=='L':f,P=[dot(row,f)for row in G],ip(P)
        else:f,P=[y*v for y,v in zip(cl,f)],[z]+P
        words[w]=(f,P)
        if n<=3:
            for val,y in zip(pool(f),ys):ck(val,ev(P,y))
actual_d=[v-y*y/2 for v,y in zip(words['LY'][0],cl)]
ck(actual_d[2],dirty);ck(actual_d[4],-dirty)
Yd=[y*v for y,v in zip(cl,actual_d)]
basis=[[y**k for y in cl]for k in range(4)]+[actual_d,Yd]
solve([[v[i]for v in basis]for i in (0,1,2,4,6,7)],[o]+[z]*5)
for a_,b_ in zip(pool([dot(row,Yd)for row in G]),dd):ck(a_,4*a*b_)
for a_,b_,y in zip(pool([dot(row,[v**3 for v in cl])for row in G]),pp,ys):ck(a_-y**4/4,b_)

sites=[z,o,t,r/p]
basis=[]
for i,y in enumerate(sites):
    L0=nd(x for j,x in enumerate(sites)if i!=j)
    basis.append([v/ev(L0,y)for v in L0])
def lag(i,x):
    return prod((x-y)/(ys[i]-y)for j,y in enumerate(ys[:4])if j!=i)
frame=[[pp[i],dd[i]]for i in (0,3)]
n=0
for w,(fv,F) in words.items():
    if len(w)!=4:continue
    lift=[fv[0],(fv[2]+fv[4])/2,fv[6],fv[7]]
    dec=[sum(v*pol[k]for v,pol in zip(lift,basis))for k in range(4)]+[z]
    f=[v-w for v,w in zip(F,dec)]
    a0,b0=solve(frame,[ev(f,o),ev(f,t)])
    Phi=[a0*v+b0*w for v,w in zip(pp,dd)]
    for val,y,q in zip(pool(fv),ys,Phi):ck(ev(F,y)-val,q)
    inn=[ev(f,ys[i])-Phi[i]for i in (1,2,3)]
    ck(inn[-1],z)
    Tv=[-ev(ip(f),y)+dot(tap,inn)for y,tap in zip(ys,[[ep],[],[vk],ts,rs+[ct]])]
    ck(g[4]*Tv[4],sum(g[i]*Tv[i]*lag(i,ys[4])for i in range(4)))
    high=[g[i]*(Tv[i]-f[3]*pp[i])for i in range(4)]
    at1=sum(v*lag(i,tau)for i,v in enumerate(high))
    atxi=high[2]
    ck(Axi*at1-Aone*atxi,z)
    n+=1
assert n==16
print("11 distinct actual scalar sites: degree-11 quadrature, both signs, minimum |mass| > 1.24e-8")
print("strict physical 0,a,p1,s,p2,u,t,r; all six later s/u/t tap amplitudes live")
print("live u is the common action zero, not a zero mass; true old cubic rank six")
print("14 ordinary lower words and all 16 original fourth r/highest pairs on actual chronological rows")

# Independent literal sixth check: no use of the compensated input basis
# to construct this deficit. Compute its causal-functional kernel on the
# actual supported cubic decoder and compare its projective primitive.
from uz_exact import cross
Va=[nd(sites)]
for V in ([z,dd[0],dd[3],dd[4]],[z,pp[0],pp[3],pp[4]]):
    Va.append([dot(V,[L[k]for L in basis])for k in range(4)]+[z])
Srow=[ev(v,s)-h for v,h in zip(Va,[z,dd[1],pp[1]])]
Urow=[ev(v,u)-h for v,h in zip(Va,[z,dd[2],pp[2]])]
Kstar=cross(Srow,Urow)
assert any(0 not in v for v in Kstar)
F=[v/p**i for i,v in enumerate(ip([dot(list(v),Kstar)for v in zip(*Va)]))]
exactF=list(map(E,m['f']))
gauge=next(i for i,v in enumerate(F)if 0 not in v)
sc=exactF[gauge]/F[gauge]
assert 0 not in sc
for a_,b_ in zip(F,exactF):ck(sc*a_,b_)
early=phys[:5]
gJF=[v*ev(F,y)for v,y in zip(g,early)]
def phy_lag(i,x):
    return prod((x-y)/(early[i]-y)for j,y in enumerate(early[:4])if i!=j)
ck(gJF[4],sum(gJF[i]*phy_lag(i,r)for i in range(4)))
sgn=[]
for i,x in enumerate(roots,5):
    cofactor=[nd(y for j,y in enumerate(phys)if i!=j)]
    gx=J(cofactor[0])
    mx=prod(x-y for y in early)
    actual=(gx*ev(F,x)-sum(gJF[i]*phy_lag(i,x)for i in range(4)))/mx
    model=ev(list(map(E,m['six'])),x)
    ck(sc*actual,model)
    assert 0 not in model
    sgn.append(1 if model>0 else -1)
assert sgn==[1,1,-1,1]
print("independent literal six-node divided differences all nonzero: signs",sgn)
