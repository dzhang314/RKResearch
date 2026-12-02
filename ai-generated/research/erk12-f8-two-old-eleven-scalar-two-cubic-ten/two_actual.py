"""Exact two-cubic-mode roots and original rank-four grade-four landing."""
from two_cubic_mesh import *
from itertools import product,combinations
ctx.dps=150
p,s,u,t,r=map(Q,(".2",".1",".16",".8",".9"))
P,V,PP,h=make_two(p,s,u,t,r)
S=Poly.from_list(list(reversed([Rational(str(c))for c in P])),Symbol("eta"))
S5=next(v for v,m in S.factor_list()[1]if v.degree()==5)
I=fmpq_poly([Q(S5.nth(k))for k in range(6)])
assert (P%I).is_zero() and I.gcd(V[-1]).degree()==0
eta=refine(I,"-16.46","-16.45",370)
W=[fval(a,eta)/fval(V[-1],eta)for a in V]
assert 0 not in fval(V[-1],eta)
mul,lp,nd,ev,ip,J,dv=ar(R)
def isolated(w,a,b):
    l,h=Q(a),Q(b);s=ev(w,R(l))
    assert s*ev(w,R(h))<0
    for j in range(290):
        m=(l+h)/2;v=ev(w,R(m))
        assert 0 not in v
        if s*v>0:l=m
        else:h=m
    return arb(R((l+h)/2),R((h-l)/2))
Roots=[isolated(W,a,b)for a,b in [(".14217",".14218"),(".34824",".34825"),(".58786",".58787"),(".91927",".91928")]]
p=R(p);o,z=R(1),R(0)
Y=[p,*map(R,[s,u,t,r]),*Roots,z,o]
assert all(abs(y-x)>R(".017")for y,x in combinations(Y,2))
g=[J(nd(y for j,y in enumerate(Y)if i!=j))for i in range(len(Y))]
wt=[a/prod(y-x for j,x in enumerate(Y)if j!=i)for i,(a,y)in enumerate(zip(g,Y))]
assert all(abs(x)>R(".0193")for x in wt)
assert any(x<0 for x in wt)and any(x>0 for x in wt)
def ck(a,b):
 d=a-b
 assert 0 in d and abs(d)<R("1e-50"),d
for j in range(12):ck(sum(w*y**j for w,y in zip(wt,Y)),o/(j+1))
y=[x/p for x in Y]
s,u,t,r,a=y[1:6]
D=lambda y:y*(y-1)
Gv=[(x-1)/b for x,b in zip(y,g)]
R0=o/g[0]
H0=[o/b-R0*x for x,b in zip(y,g)]
F0=lambda y:[y**3/3-y**4/4,y*y/2-y**3/3,z,R0*y*y/2]
don=[[y[j]*D(y[j]),D(y[j]),Gv[j],H0[j]]for j in range(1,5)]
assert abs(det(don))>R("5e11")
mat=[[a for a in row]for row in zip(*don)]
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def solve(M,b):
 A=[list(row)+[v]for row,v in zip(M,b)]
 for i in range(len(A)):
  j=next(j for j in range(i,len(A))if 0 not in A[j][i])
  A[i],A[j]=A[j],A[i];v=A[i][i];A[i]=[x/v for x in A[i]]
  for j in range(len(A)):
   if j==i:continue
   v=A[j][i];A[j]=[x-v*y for x,y in zip(A[j],A[i])]
 S=[row[-1]for row in A]
 for row,v in zip(M,b):ck(dot(row,S),v)
 return S
d1=R(6,5);d_a=-a*a/2
q=(d1+o/2)/a
sb=R(1,60);sa=(s*s/2-sb)/a
Cp,Dp=z,R(1,20)
Cs=a*a*sa+sb-s**3/3;Ds=d_a*sa+d1*sb
assert 0 not in Cs*Dp-Ds*Cp
G=[[],[a],[o-q,q],[s-sa-sb,sa,sb]]
pre=[z,a,o,s];dd=[z,d_a,d1,z]
B=solve([[x**j for x in pre]for j in range(3)]+[dd],[o,o/2,o/3+Cp,Dp])
eps=B[-1]
G.append([2*x-y for x,y in zip(B,G[2]+[z,z])])
c0=[z,a,o,o];dd=[z,d_a,d1,-d1]
M0=[[u**j for u in c0]for j in range(3)]+[dd]
el=lambda A,B,x:(A*(x-s)+B*(1-x))/(1-s)
Cf=[el(g[0]*Cp,g[1]*Cs,x)/gi for x,gi in zip(y,g)]
Df=[el(g[0]*Dp,g[1]*Ds,x)/gi for x,gi in zip(y,g)]
Y4=[None]*9;Taps=[[eps],[],[o]]
lag=lambda j,x:prod((x-v)/(Y[j]-v)for i,v in enumerate(Y[:3])if i!=j)
for j,d in enumerate(Taps):
    d0=F0(y[j])
    Y4[j]=[a+(b*d[0]if len(d)else z)for a,b in zip(d0,don[0])]
def attach(i,js,gam):
 y0=y[i]
 b=[y0,y0*y0/2,y0**3/3+Cf[i],Df[i]]
 b=[v-dot(gam,[y[j]**k for j in js])if k<3 else v for k,v in enumerate(b)]
 vv=solve(M0,b)
 row=[z]*len(G)
 for j,w in zip((0,1,2,4),vv):row[j]=w
 for j,w in zip(js,gam):row[{1:3,2:5,3:6,4:7}[j]]=w
 G.append(row)
attach(2,[1],Taps[2])
for i in range(3,9):
    k=min(i-1,4)
    A=[row[:k]for row in mat]
    truth=[sum(g[j]*Y4[j][n]*lag(j,Y[i])for j in range(3))/g[i]-b for n,b in enumerate(F0(y[i]))]
    ix=next(idx for idx in combinations(range(4),k)if 0 not in det([A[i]for i in idx]))
    gamma=solve([A[j]for j in ix],[truth[j]for j in ix])
    for row,z0 in zip(A,truth):ck(dot(row,gamma),z0)
    Taps.append(gamma);attach(i,list(range(1,k+1)),gamma)
G.append([o/p]+[z]*(len(G)-1));G.append([z]*len(G))
cl=[z,a,o,s,o,*y[2:9],o/p,z]
assert len(cl)==len(G)==14
for i,row in enumerate(G):
 assert len(row)==i
 ck(sum(row,z),cl[i])
pool=lambda data:[(data[2]+data[4])/2,data[3],*data[5:12]]
L={"":([o]*len(G),o)}
for k in range(1,5):
 for U in map("".join,product("LY",repeat=k)):
   vals,c1=L[U[1:]]
   if U[0]=="L":q,c2=[dot(row,vals)for row in G],c1/k
   else:q,c2=[v*w for v,w in zip(vals,cl)],c1
   L[U]=q,c2
   e=[a-c2*v**k for a,v in zip(pool(q),y)]
   if k<=2:
       for v in e:ck(v,z)
   elif k==3:
       for j,v in enumerate(e):ck(g[j]*v,el(g[0]*e[0],g[1]*e[1],y[j]))
   else:
       for j,v in enumerate(e):ck(g[j]*v,sum(g[i]*e[i]*lag(i,Y[j])for i in range(3)))
D0=[v-y*y/2 for v,y in zip(L["LY"][0],cl)]
U=[dot(row,D0)for row in G]
V=[a-y**3/3 for a,y in zip(L["LYY"][0],cl)]
F=[[v**k for v in cl]for k in range(4)]+[D0,[x*y for x,y in zip(cl,D0)],U,V]
assert 0 not in det([[v[i]for v in F]for i in range(8)])
print("exact simple quintic mesh",eta.str(15,radius=False),"four real W roots",*[r.str(13,radius=False)for r in Roots])
print("actual two independent cubic profiles; original literal through-r cubic frame rank eight")
print("all 16 actual fourth errors in RP2; nonzero s/u/t/r determinant",det(don).str(13,radius=False))
