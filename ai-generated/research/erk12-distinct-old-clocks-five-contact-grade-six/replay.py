#!/usr/bin/env python3
"""An exact real five-contact inlet in the distinct old clock chart."""
import sympy as S
from sympy.polys.matrices import DomainMatrix
from functools import lru_cache
from math import prod

F=S.Rational
rv=S.symbols("r0");av=S.symbols("a")
E=S.QQ.frac_field(av)
a,=E.gens
C=E.convert
z,o=E.zero,E.one
ts=[F(9,110),F(11,30),F(25,44),F(16,15)]
b,x,y,v=[C(1-q)for q in ts]
h=C(F(7,10))
s=C(F(7,12))
assert sum(ts)==F(25,12) and prod(ts)==F(1,55)
assert len(set([a,b,x,y,h,v,0,1]))==8
def K(t):return t*(t-1)
J=lambda t:-(1-t)**2*(2*t+1)/6
JT=lambda t:-(1-t)**2*(3*t*t+2*t+1)/12
J5=lambda t:(2*t-1)*(66*t**4-132*t**3+84*t*t-18*t+1)/132
W=lambda t:o-t
D=lambda T:[(3*(1-T)**2-5*(1-T)+2)/2,9*(1-T)*T/2,3*(1-T)**2-2*(1-T)]
I=lambda T:[(1-T)**3/2-5*(1-T)**2/4+1-T,9*(1-T)**2/4-3*(1-T)**3/2,(1-T)**3-(1-T)**2]
rr=C(F(1,3));aa=C(F(2,3))
def dm(M):return DomainMatrix(M,(len(M),len(M[0])),E)
def sol(M,Y):return [p[0]for p in dm(M).inv().matmul(dm([[v]for v in Y])).to_list()]
dot=lambda a,b:sum((u*v for u,v in zip(a,b)),z)
lag=lambda t,ns,ws:sum((w*prod((t-s)/(u-s)for s in ns if s!=u)for u,w in zip(ns,ws)),z)
T=[a,b,x,y,h]
B=[[z]*5 for _ in T]
xx=lambda T: (1-T)**3
k0=[K(t)for t in T]
k1=[t*K(t)for t in T]
k2=[xx(a)+6*J(a)]+[xx(t)for t in T[1:]]
assert not k2[0]-3*(1-a)*K(a)
B[1][0]=J(b)/K(a)
bu=dot(B[1],k1)-JT(b)
bv=dot(B[1],k2)-(1-b)**4/4
assert bu
rat=bv/bu
B[2][:2]=sol([k0[:2],[j-rat*g for j,g in zip(k2[:2],k1[:2])]],
           [J(x),(1-x)**4/4-rat*JT(x)])
xu=dot(B[2],k1)-JT(x)
ww=lambda t:W(t)*lag(t,[b,x],[bu/W(b),xu/W(x)])
mp=[k0,k1,k2]
B[3][:3]=sol([r[:3]for r in mp],[J(y),JT(y)+ww(y),(1-y)**4/4+rat*ww(y)])
hk=[0,1,2]
B[4][:3]=sol([r[:3]for r in mp],[J(h),JT(h)+o,(1-h)**4/4+rat])

@lru_cache(None)
def n(t):return 1+sum(n(v)for v in t)
@lru_cache(None)
def tr(k):
    if k==1:return ((),)
    ts=[t for i in range(1,k)for t in tr(i)]
    def gen(i,r):
        if r==0:yield ();return
        for j in range(i,len(ts)):
            t0=ts[j];c=n(t0)
            if c>r:break
            for it in gen(j,r-c):yield(t0,)+it
    return tuple(gen(0,k-1))
def ma(T,B):
    N=len(T)+3
    A=[[z]*N for t in range(N)]
    A[1][0]=aa;A[2][:2]=[o/4,3*o/4]
    for i,t in enumerate(T):
        A[i+3][:3]=[w-dot(B[i],[D(r)[j]for r in T])for j,w in enumerate(I(t))]
        A[i+3][3:]=B[i]
    assert all(not(sum(r,z)-(o-t)) for r,t in zip(A[3:],T))
    return A
def root(A):
    @lru_cache(None)
    def p(t):
        x=[o]*len(A)
        for c in t:
            v=p(c)
            x=[a*n(c)*dot(r[:i],v[:i])for i,(a,r)in enumerate(zip(x,A))]
        return x
    return p
A=ma(T,B)
p=root(A)
def Sg(t):
    pr=p(t)
    return [pr[3+i]-dot(D(v),pr[:3])for i,v in enumerate(T)]
for tree in tr(3):
    src=Sg(tree)
    assert all(not v for v in src) or all(not(v+2*x) for v,x in zip(src,k0))
for tree in tr(4):
    src=Sg(tree)
    cc=sol([[r[i]for r in mp]for i in range(3)],src[:3])
    assert all(not(dot(cc,[r[i]for r in mp])-s) for i,s in enumerate(src))
    for i,U in zip(range(1,5),[bu,xu,ww(y),o]):
        s0=dot(A[i+3],p(tree))-(1-T[i])**4/4
        assert not s0-U*(cc[1]+rat*cc[2])
print('Actual size-three and four source identities verified on all five raw donors.',flush=True)
M=mp+[Sg(t)for t in tr(5)]
Y0=[J(v),JT(v)+ww(v),(1-v)**4/4+rat*ww(v)]
for t in tr(5):
    pr=p(t)
    Ed=[(dot(A[i+3],pr)-(1-T[i])**5/5)/W(T[i])for i in [1,2,3]]
    Y0.append((1-v)**5/5-dot(I(v),pr[:3])+W(v)*lag(v,T[1:4],Ed))
jj=dm(M).transpose().rref()[1]
assert jj==(0,1,2,3,6)
pivot4=dm([M[i]for i in jj]).det()
bz=sol([M[i]for i in jj],[Y0[j]for j in jj])
err=[w-dot(bz,r)for r,w in zip(M,Y0)]

fac=None
for e in err:
 if not e:continue
 pp=e.numer
 fac=pp if fac is None else fac.gcd(pp)
assert [j for j,t in enumerate(err)if t]==[8,9,10,11]
assert fac is not None
gg=fac.monic()
GG=S.Poly(gg.as_expr(),av,domain=S.QQ)
assert GG.degree()==2 and GG.is_irreducible and GG.count_roots(-S.oo,S.oo)==2
assert GG.clear_denoms()[1].as_expr()==189573017920*av**2-1337156190254*av+1146514246897
bi=GG.intervals(eps=F(1,10**8))
assert len(bi)==2 and all(q==1 for _,q in bi)
assert F(998,1000)<bi[0][0][0]<bi[0][0][1]<1 and 6<bi[1][0][0]<bi[1][0][1]<F(61,10)
print('Irreducible quadratic rough clock: two real roots, in (0.998,1) and (6,6.1).',flush=True)

FF=S.QQ.algebraic_field((GG,av))
zero,one=FF.zero,FF.one
def ev(a0):
  def ex(poly):
   v=zero
   for c in poly.to_dense():v=v*FF.unit+FF.convert(c)
   return v
  return ex(a0.numer)/ex(a0.denom)
assert ev(pivot4)
assert ev(dm([k0[:2],[j-rat*g for j,g in zip(k2[:2],k1[:2])]]).det())
assert ev(dm([r[:3]for r in mp]).det())
assert ev(K(a)) and ev(J(a)) and ev(bu) and ev(xu)
assert all(not ev(w)for w in err)
assert len(set(T[1:]+[z,o,s,v]))==len(T[1:]+[z,o,s,v])
assert all(ev(a-u)for u in T[1:]+[z,o,s,v])
assert ev(bz[4])
print('All rough clocks, original lower pivots, trace denominators and live helper tap are nonzero in both embeddings.',flush=True)
TA=T+[v]
BA=[row+[z]for row in B]+[bz+[z]]
A4=ma(TA,BA)
# build actual fifth row through a scalar-distribution identity
T5=T[1:4]+[v,s]
N=10
X0=[o, o-aa,z]+TA+[s]
assert len(X0)==N
ss0=[4,5,6,8,9]
gamma=[prod((o-u)/(t-u)for j,u in enumerate(T5)if j!=i)for i,t in enumerate(T5)]
Ga=lambda p:dot(gamma,[p(t)for t in T5])
assert all(Ga(lambda x:x**j)==o for j in range(5))
assert Ga(lambda x:x**5)==C(F(131,132))
assert Ga(lambda x:x**6)==C(F(257,264))
assert not Ga(J5) and not Ga(lambda x:x*J5(x))
assert Ga(lambda x:x*x*J5(x))
c=-o/5
Lm=[z]*N
for ix,t,g in zip(ss0[:4],T5[:4],gamma[:4]):Lm[ix]=c*(t-s)*g
Lm[0]=Ga(lambda t:o-t)-sum(Lm,z)
for j in range(6):
 assert dot(Lm,[t**j if j else o for t in X0])==Ga(lambda t:(o-t**(j+1))/(j+1))
for j in range(3):
 ww0=[z]*N
 for k,t in zip(ss0,T5):ww0[k]=(o-t)*t**j
 assert not dot(Lm,ww0)
assert not Lm[7]
A5raw=[r+[z]for r in A4]
last=[(Lm[j]-sum((gamma[i]*A5raw[k][j]for i,k in enumerate(ss0[:4])),z))/gamma[-1]for j in range(N)]
A5raw.append(last)
assert all(not A5raw[i][j]for i in range(N)for j in range(i,N))
assert all(sum(row,z)==o-t for row,t in zip(A5raw,X0))
assert last[7] and last[8] and ev(last[7]) and ev(last[8])
# Exact arithmetic in lifted quadratic field, not only at a generic symbolic extension.
A5=[[ev(t)for t in row]for row in A5raw]
T0=list(map(ev,X0));g0=list(map(ev,gamma));id0=ss0
@lru_cache(None)
def p5(t):
 v=[one]*N
 for u in t:
    w=p5(u)
    v=[v0*n(u)*sum((u0*v1 for u0,v1 in zip(row[:i],w[:i])),zero)for i,(v0,row)in enumerate(zip(v,A5))]
 return v
@lru_cache(None)
def fact(t):return n(t)*prod(fact(u)for u in t)
@lru_cache(None)
def phi(t):
 v=[one]*N
 for u in t:
    w=phi(u)
    v=[v0*sum((u0*v1 for u0,v1 in zip(row[:i],w[:i])),zero)for i,(v0,row)in enumerate(zip(v,A5))]
 return v
total=0
for k in range(1,7):
 for t in tr(k):
  assert p5(t)==[w*fact(t)/k for w in phi(t)]
  total+=1
assert total==37
def lin(t):
 return sum((u*v for u,v in zip(t,g0)),zero)
def dd(t,i):
 return sum((u*v for u,v in zip(t,A5[i][:i])),zero)
def err0(tr,i):
 return dd(p5(tr)[:i],i)-(one-T0[i])**n(tr)/n(tr)
for k in range(1,7):
 for tree in tr(k):
  vs=[err0(tree,i)for i in id0]
  assert not lin(vs),(k,tree)
  if k<=5:
    S0=[ev(t)for t in T5]
    deg=k-3
    if k<=3:
      assert all(not a0 for a0 in vs)
    else:
      qg=[r/(one-t)for r,t in zip(vs,S0)]
      for j in range(deg+1,len(S0)):
       evv=sum((qg[k0]*prod((S0[j]-S0[k1])/(S0[k0]-S0[k1])for k1 in range(deg+1)if k1!=k0)for k0 in range(deg+1)),zero)
       assert evv==qg[j],(k,j,tree)
M6=[r+[add]for r,add in zip(mp,[K(v),v*K(v),xx(v)])]
pr4=root(A4)
for tree in tr(5):
 p=pr4(tree)
 M6.append([p[i+3]-dot(D(t),p[:3])for i,t in enumerate(TA)])
rm6=DomainMatrix([[ev(t)for t in row]for row in M6],(len(M6),6),FF)
assert rm6.rank()==5
print('Rank five on the first six raw donors; both the helper and prior honest tap into the fifth row are nonzero.',flush=True)
# W=J5/R proportional X on all five nodes.
TT=S.symbols('T')
H=S.Poly(prod(TT-E.to_sympy(t)for t in T5),TT,domain=S.QQ)
Jp=S.Poly((2*TT-1)*(66*TT**4-132*TT**3+84*TT*TT-18*TT+1)/132,TT,domain=S.QQ)
Rc=(Jp-H).exquo(S.Poly(1-TT,TT))
assert Rc.degree()==2 and Rc.gcd(Jp).degree()==0 and Rc.LC()
R=Rc.monic()
assert all(R.eval(E.to_sympy(t)) and Jp.eval(E.to_sympy(t))for t in T5)
assert all(R.eval(E.to_sympy(t))*(1-E.to_sympy(t))==Jp.eval(E.to_sympy(t))/Rc.LC()for t in T5)
assert R.as_expr()==TT**2-F(346978,231345)*TT+F(453227,925380)
print('Quadratic cofactor coprime to Jacobi polynomial; its five original ratios are proportional to X.',flush=True)
print('All 17 lower primitive traces and 20 size-six cubic cofactor traces verified by both original profile recursions.',flush=True)
def Df(t):return [(3*(1-t)**2-5*(1-t)+2)/2,9*(1-t)*t/2,3*(1-t)**2-2*(1-t)]
rawT=T0[3:]
def Sraw(t,nn):
  pp=p5(t)
  return [pp[3+i]-sum((u*v for u,v in zip(Df(tt),pp[:3])),zero)for i,tt in enumerate(rawT[:nn])]
def matd(v):return DomainMatrix(v,(len(v),len(v[0])),FF)
def alltr(k):return [t for j in range(1,k+1)for t in tr(j)]
ranks=[]
for k in range(2,7):
  ids=alltr(k);rr=[matd([Sraw(t,j)for t in ids]).rank()for j in (5,6,7)]
  ranks.append(rr)
assert ranks==[[0,0,0],[1,1,1],[3,3,3],[5,5,5],[5,6,7]]
print('Actual compensated ranks at widths 5,6,7: through size 5 [5,5,5], through size 6 [5,6,7].',flush=True)
for j in [6,7]:
 NN=matd([Sraw(t,j)for t in alltr(5)]).nullspace().to_list()
 assert len(NN)==j-5
 for w in NN:
  assert all(sum((u*v for u,v in zip(w,Sraw(t,j))),zero) for t in tr(6))
 print('Each vector of the selected lower null basis at raw width',j,'changes every actual size-six read.',flush=True)
# At fifth size-six, cubic coefficient values can be genuine.
def interp(vals,nx):
  M=matd([[t**j if j else one for j in range(len(nx))]for t in nx])
  return [x[0]for x in M.inv().matmul(matd([[v]for v in vals])).to_list()]
E6c=[]
for tree in tr(6):
 vals=[err0(tree,i)/(one-T0[i])for i in id0]
 coeff=interp(vals[:4],[T0[i]for i in id0[:4]])
 assert vals[4]==sum((c*T0[id0[-1]]**j for j,c in enumerate(coeff)),zero)
 E6c.append(coeff)
assert all(row[-1] for row in E6c)
print('All twenty original size-six cofactor cubics have nonzero leading coefficient; no ordinary order is asserted.',flush=True)
# A physically distinct sixth honest clock must fit all of the same
# low traces and the actual nonunary size-six traces.
Pol=FF.poly_ring(TT);pT=Pol.gens[0];pz=Pol.zero;po=Pol.one
co=lambda a:Pol.ring.ground_new(a)
PC=lambda p:sum((co(FF.convert(q))*pT**j for (j,),q in p.terms()),pz)
Jj=PC(Jp);Rr=PC(R);scale=FF.convert(Rc.LC())
DD=[(po-pT)**3/2-5*(po-pT)**2/4+po-pT,
    9*(po-pT)**2/4-3*(po-pT)**3/2,
    (po-pT)**3-(po-pT)**2]
def ctrace(t):
 k=n(t)
 if k<4:return []
 vals=[err0(t,j)/(one-T0[j])/scale for j in id0[:k-2]]
 return interp(vals,[T0[j]for j in id0[:k-2]])
def trow(t):
 k=n(t);pp=p5(t)
 val=Rr*((po-pT)**k*co(one/k)-sum((u*co(v)for u,v in zip(DD,pp[:3])),pz))
 return val+Jj*sum((co(v)*pT**j for j,v in enumerate(ctrace(t))),pz)
ideg=[t for t in alltr(6)if n(t)<6 or len(t)>1]
Y=[trow(t)for t in ideg]
Mm=matd([Sraw(t,7)for t in ideg]);jM=Mm.transpose().rref()[1]
assert len(jM)==6
jR=matd([Sraw(ideg[k],7)for k in jM]).rref()[1]
Mi=matd([[Sraw(ideg[k],7)[j]for j in jR]for k in jM]).inv().to_list()
Y0=[Y[k]for k in jM]
Bpossible=[pz]*7
for j,row in zip(jR,Mi):
 Bpossible[j]=sum((co(v)*q for v,q in zip(row,Y0)),pz)
e2=[v-sum((co(u)*q for u,q in zip(Sraw(t,7),Bpossible)),pz)for t,v in zip(ideg,Y)]
gcd=None
for e in e2:
 if e:gcd=e if gcd is None else gcd.gcd(e)
assert gcd==PC(H)*(pT-po)
print('Fixed sixth-row veto: the independent low/nonunary rank is six and the complete compatibility gcd is H5(T)*(T-1).',flush=True)
