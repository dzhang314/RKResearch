import numpy as np

import sympy as s
from sympy.polys.rings import ring

R,Y,a,f=ring("Y,a,f",s.ZZ)
def D(x):return 132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
def L(x):return 924*x**6-2772*x**5+3150*x**4-1680*x**3+420*x*x-42*x+1
K=(f-a)*D(a)*D(f)*L(Y)-((f-Y)*L(a)*D(f)+(Y-a)*L(f)*D(a))*D(Y)
K=K.exquo((Y-a)*(Y-f)*(f-a)).primitive()[1]
assert [K.degree(i) for i in range(3)] == [4, 4, 4]
j4=sum(v*a**l*(1-Y)**(4-l)*a**j*f**k for (l,j,k),v in K.items())
ll=[R.from_dict({(0,j,k):v for (l,j,k),v in j4.items() if l==i}) for i in range(5)]
L0=ll[4];e=[L0]+[(-1)**i*ll[4-i] for i in range(1,5)]

S,d,aa,ff=ring("d,a,f",s.ZZ)
def rr(q):return S.from_dict({(0,i,j):v for (k,i,j),v in q.items() if not k})
h=rr(L0);E=list(map(rr,e));b=ff-aa
K4=99*aa**4-165*aa**3+90*aa**2-18*aa+1
DA=ff*(10*aa-9*ff);DB=b*(ff*(20*aa-3)-aa);DC=-20*aa*ff*b*K4
A=DA*d**2+DB*d+DC
B=(ff**2*(E[1]+(20*aa-4)*h)-4*ff*b*h)*d**2+(h*b*b+ff*b*(10*E[4]-E[2])-20*aa*ff**2*K4*h)*d+b*b*(E[3]-5*E[4])
P=(E[4]-h*d*d)**2*(E[2]*d-E[4]-h*d*d)-d*d*(E[3]-E[1]*d)*(E[1]*E[4]-E[3]*h*d)
def simple(q,guards):
 info=[]
 for g in guards:
   t=0
   Q=q
   while not q.rem(g):q=q.exquo(g);t+=1
   if t:info.append((str(g)[:60],t))
 return q.primitive()[1],info
guards=[aa,ff,ff-aa,ff-1,aa-1,10*aa-9*ff,D(aa),D(ff),h]

BA=simple(B.prem(A),[ff])[0]
PA=P.prem(A).primitive()[1]
AA,FF=s.symbols('a f')
def projected(r,t,guards):
 v=r.resultant(t).primitive()[1]
 x=[v.ring.from_expr(q.as_expr()) for q in guards]
 return simple(v,x)[0]
AB=projected(A,BA,[ff-aa,10*aa-9*ff])
BP=projected(BA,PA,[10*aa-9*ff])
assert [[q.degree(i) for i in range(2)] for q in [AB,BP]] == [[24,14],[41,28]]
Aorig=A
def up(expr,var,p=None):return s.Poly(expr,var,modulus=p) if p else s.Poly(expr,var)
def by_f(q):
    return [[int(q.get((i,j),0)) for i in range(q.degree(0)+1)]
            for j in range(q.degree(1)+1)]
sf,mf=map(by_f,[AB,BP]);sd,md=len(sf)-1,len(mf)-1
cap=md*AB.degree(0)+sd*BP.degree(0)
assert cap == 1246
def factor_degrees(q,p):
 inv=[0]+[pow(i,-1,p) for i in range(1,p)]
 assert 4*(q.degree()+1)*(p-1)**2<2**63
 def tr(u):
  nz=np.flatnonzero(u)
  return u[:int(nz[-1])+1] if len(nz) else u[:0]
 def scal(u,t):return u*t%p
 def mon(u):return scal(u,inv[int(u[-1])])
 def dvr(u,v):
  if len(u)<len(v):return np.array([],dtype=np.int64),u.copy()
  u=u.copy();Q=np.zeros(len(u)-len(v)+1,dtype=np.int64);c=inv[int(v[-1])]
  for j in range(len(u)-1,len(v)-2,-1):
   k=int(u[j])*c%p;Q[j-len(v)+1]=k
   if k:u[j-len(v)+1:j+1]=(u[j-len(v)+1:j+1]-k*v)%p
  return tr(Q),tr(u)
 def gc(u,v):
  while len(v):
   u,v=v,dvr(u,v)[1]
  return mon(u)
 def diff(u,v):
  if len(u)>=len(v):
   u=u.copy();u[:len(v)]=(u[:len(v)]-v)%p;return tr(u)
  return tr((-diff(v,u))%p)
 def mult(u,v):
  if not len(u) or not len(v):return np.array([],dtype=np.int64)
  return tr(np.convolve(u,v)%p)
 def ddf(u):
  if len(u)<=1:return []
  if len(u)==2:return [1]
  x=np.array([0,1],dtype=np.int64)
  def mkmod(v):
   l=len(v)
   r=v[::-1]
   I=np.zeros(l,dtype=np.int64);I[0]=inv[int(r[0])]
   for k in range(1,l):
    I[k]=(-int(np.dot(r[1:k+1],I[k-1::-1]))*int(I[0]))%p
   def reduce(z):
    a=len(z)-l+1
    if a<=0:return z
    q=np.convolve(z[::-1][:a],I[:a])[:a][::-1]%p
    return tr((z-np.convolve(q,v))[:l-1]%p)
   return reduce

  v=mon(u); reduce=mkmod(v); N=p
  y=np.array([1],dtype=np.int64);b=x
  while N:
   if N&1:y=reduce(mult(y,b))
   N>>=1
   if N:b=reduce(mult(b,b))
  nn=len(v)-1;powers=np.zeros((nn,nn),dtype=np.int64)
  z=np.array([1],dtype=np.int64);h=y
  for i in range(nn):
   powers[i,:len(z)]=z
   if i+1<nn:z=reduce(mult(z,h))
  out=[];d=1;w=np.zeros(nn,dtype=np.int64);w[1]=1
  while len(v)-1>=2*d:
   w=w@powers%p
   g=gc(v,diff(tr(w),x))
   if len(g)>1:
    out.extend([d]*((len(g)-1)//d))
    v0,r=dvr(v,g);assert not len(r)
    v=mon(v0)
   d+=1
  if len(v)>1:out.append(len(v)-1)
  return out

 return ddf(np.array([int(q.nth(i))%p for i in range(q.degree()+1)],dtype=np.int64))


from math import factorial
from multiprocessing import get_all_start_methods, get_context
from sympy.polys.domains import ZZ
from sympy.polys.euclidtools import dup_prs_resultant

AA,FF,DD=s.symbols("a f d")
def univariate(q):
    return s.Poly(q,AA).clear_denoms()[1].primitive()[1]
def line(q,v):
    return univariate(q.as_expr().subs(FF,v))
B4=univariate(99*AA**4-231*AA**3+189*AA**2-63*AA+7)
K4p=univariate(K4.as_expr())
Dpoly=univariate(D(AA))
Q8=line(AB,0).exquo(univariate(AA**6)*B4).primitive()[1]
T19=line(AB,10*AA/9).gcd(line(BP,10*AA/9)).exquo(univariate(AA**6)).primitive()[1]
H8=univariate(((D(aa)*L(aa).diff(aa)-L(aa)*D(aa).diff(aa))*aa
               -D(aa)*(D(aa)+L(aa))).exquo(aa**2).as_expr())
RR,U,V=ring("f,a",s.ZZ)
lc,mc=(RR.from_dict({(j,i):v for (k,i,j),v in BA.items() if k==k0}) for k0 in (1,0))
locus=univariate(lc.resultant(mc).as_expr())
ls_factors=locus.factor_list()[1]
assert [(g.degree(),m) for g,m in ls_factors] == [(1,4),(1,15),(4,2),(4,4),(8,1),(9,1),(86,1)]
U9,S86=(next(g for g,m in ls_factors if g.degree()==i) for i in (9,86))
def same_up_to_sign(p,q):
    return p == q or p == -q
assert same_up_to_sign(locus,univariate(AA**15)*Dpoly**4*K4p**2*H8*U9*S86)
assert [(g.degree(),g.is_irreducible) for g in (B4,K4p,Q8,T19)] == [(4,True),(4,True),(8,True),(19,True)]
factors=[(univariate(AA),119),(B4,3),(K4p,3),(Q8,5),(T19,4),
         (Dpoly,32),(S86,2),(H8,1)]
assert sum(g.degree()*e for g,e in factors)==599
assert BA.degree(0)==PA.degree(0)==1

def at_f(Q,a0,p):
    r={}
    for (i,j),v in Q.items():
      r[(j,)]=(r.get((j,),0)+int(v)*pow(a0,i,p))%p
    return s.Poly.from_dict(r,FF,modulus=p)
def at_rev(Q,a0,p):
    r={}
    for (j,i),v in Q.items():
      r[(j,)]=(r.get((j,),0)+int(v)*pow(a0,i,p))%p
    return s.Poly.from_dict(r,FF,modulus=p)
def at_d(Q,a0,f0,p):
    r={}
    for (k,i,j),v in Q.items():
      r[(k,)]=(r.get((k,),0)+int(v)*pow(a0,i,p)*pow(f0,j,p))%p
    return s.Poly.from_dict(r,DD,modulus=p)
def at_pt(Q,a0,f0,p):
    return sum(int(v)*pow(a0,i,p)*pow(f0,j,p) for (i,j),v in Q.items())%p
def pole_place(g,a0,p):
    assert s.isprime(p)
    assert int(g.LC())%p and int(g.eval(a0))%p==0
    assert int(g.diff().eval(a0))%p

def exceptional_fibres():
    den=200*AA-39
    nn=200*AA*K4p.as_expr()
    assert K4p.eval(s.Rational(39,200))
    result=[]
    for Q in [B,P]:
        cq=s.Poly(Q.as_expr(),DD)
        pol=univariate(sum(cq.nth(i).subs(FF,10*AA/9)*nn**i*den**(cq.degree()-i)
                           for i in range(cq.degree()+1)))
        for guard in [AA,AA-1,10*AA-9,D(AA),D(10*AA/9),den,K4p.as_expr()]:
            while (dr:=pol.gcd(univariate(guard))).degree()>0:
                pol=pol.exquo(dr).primitive()[1]
        result.append(pol)
    assert [g.degree() for g in result]==[19,54] and result[0].gcd(result[1]).degree()==0

    for g,p,a0,f0,deg_a in [(K4p,23,9,9,2),(U9,23,8,14,1),(S86,31,7,6,2)]:
        pole_place(g,a0,p)
        l0,m0=at_rev(lc,a0,p),at_rev(mc,a0,p)
        assert l0.degree()==lc.degree(0) or m0.degree()==mc.degree(0)
        assert l0.gcd(m0).monic()==s.Poly(FF-f0,FF,modulus=p)
        a0d,p0d=at_d(Aorig,a0,f0,p),at_d(P,a0,f0,p)
        assert [a0d.degree(),p0d.degree()]==[deg_a,6]
        assert a0d.gcd(p0d).degree()==0

    for g,z in [(B4,0),(K4p,AA),(Q8,0),(T19,10*AA/9)]:
        assert all(line(Q,z).rem(g).is_zero for Q in (AB,BP))
    assert all(not univariate(sum(c*AA**i for (j,i),c in Q.items()
                                  if j==Q.degree(0))).rem(S86).is_zero for Q in (lc,mc))
    for z in [0,AA,10*AA/9]:
        assert any(not line(Q,z).rem(S86).is_zero for Q in (lc,mc))
    for g,p,a0,f0 in [(B4,13,8,0),(K4p,23,9,9),(Q8,13,12,0),
                       (T19,13,5,7),(S86,43,33,40)]:
        pole_place(g,a0,p)
        l0,m0=at_f(AB,a0,p),at_f(BP,a0,p)
        assert [l0.degree(),m0.degree()]==[14,28]
        assert l0.gcd(m0).monic()==s.Poly(FF-f0,FF,modulus=p)
    print("exact quadratic/linear degeneracies and five guard fields: pass",flush=True)

def evaluate_ratio(x):
    def horner(coeffs):
        v=0
        for c in reversed(coeffs):
            v=v*x+c
        return v
    h,k=([horner(row) for row in reversed(M)] for M in [sf,mf])
    assert h[0] and k[0] # all 1247 integer points have their full f-degrees
    n,_=dup_prs_resultant(k,h,ZZ) # f-degrees 28,14, swap sign is even
    guard=1
    for g,j in factors:
        guard*=int(g.eval(x))**j
    assert guard
    val,r=divmod(int(n),guard)
    assert not r
    return val

def integer_residual():
    nodes=range(1,cap+2)
    if "fork" in get_all_start_methods():
        with get_context("fork").Pool(3) as pool:
            vals=pool.map(evaluate_ratio,nodes,chunksize=12)
    else:
        vals=list(map(evaluate_ratio,nodes))
    c=[]
    while vals:
        n=len(c)
        q,r=divmod(vals[0],factorial(n))
        assert not r
        c.append(q)
        vals=[v-u for u,v in zip(vals,vals[1:])]
    assert c[594] and not any(c[595:])
    print("1247 exact integer resultants; guard degree 599; exact quotient degree 594",flush=True)
    return c[:595]

def modular_polynomial(ci,p):
    out=np.zeros(len(ci),dtype=np.int64)
    basis=np.array([1],dtype=np.int64)
    for i,c in enumerate(ci):
        out[:i+1]=(out[:i+1]+(c%p)*basis)%p
        basis=np.convolve(basis,[-i-1,1])%p
    return s.Poly.from_dict({(i,):int(v) for i,v in enumerate(out) if v},AA,modulus=p)

def certify_degree(ci,prime_partitions):
    keep=set(range(len(ci)))
    for p,want in prime_partitions:
        assert s.isprime(p) and ci[-1]%p
        q=modular_polynomial(ci,p)
        assert q.degree()==594
        sq=q.sqf_list()[1]
        got=sum((factor_degrees(v,p)*m for v,m in sq),[])
        assert sorted(got)==want,(p,got)
        allow={0}
        for n in got:allow|={i+n for i in allow}
        keep&=allow
        print(p,want,"remaining factor degrees",len(keep),flush=True)
    assert keep=={0,594}

def simple_place(ci):
    p,a0,f0,d0=23,4,10,20
    assert all(int(g.eval(a0))%p for g,j in factors)
    l0,m0=at_f(AB,a0,p),at_f(BP,a0,p)
    assert [l0.degree(),m0.degree()]==[14,28]
    assert l0.gcd(m0).monic()==s.Poly(FF-f0,FF,modulus=p)
    assert at_pt(AB.diff(1),a0,f0,p)==11
    assert (at_pt(AB.diff(1),a0,f0,p)*at_pt(BP.diff(0),a0,f0,p)-
            at_pt(AB.diff(0),a0,f0,p)*at_pt(BP.diff(1),a0,f0,p))%p==9
    mod_R=modular_polynomial(ci,p)
    assert int(mod_R.eval(a0))%p==0 and int(mod_R.diff().eval(a0))%p
    linear=at_d(BA,a0,f0,p)
    assert linear.degree()==1 and int(linear.LC())%p==21 and int(linear.eval(d0))%p==0
    assert all(x%p for x in [a0,f0,f0-a0,d0,D(a0),D(f0),D(1-f0),10*a0-9*f0,
                              at_d(h,a0,f0,p).eval(0)])
    return p,a0,f0,d0

def null_mod(A,p,n):
 A=[list(map(lambda x:int(x)%p,row)) for row in A];piv=[]
 for j in range(n):
  k=next((k for k in range(len(piv),len(A)) if A[k][j]),None)
  if k is None:continue
  i=len(piv);piv.append(j);A[i],A[k]=A[k],A[i]
  A[i]=[x*pow(A[i][j],-1,p)%p for x in A[i]]
  for k in range(len(A)):
   if k!=i:A[k]=[(u-A[k][j]*v)%p for u,v in zip(A[k],A[i])]
 ker=[]
 for j in range(n):
  if j not in piv:
   u=[0]*n;u[j]=1
   for i,k in enumerate(piv):u[k]=-A[i][j]%p
   ker.append(u)
 return piv,ker

def early_gate(p,a,f,d):
    X,E=s.symbols("X E")
    H=s.Matrix(5,5,lambda i,j:s.Rational(1,(i+j+3)*(i+j+4))).inv()
    def F(expr,v=X):return s.Poly(expr,v,modulus=p)
    def red(v):return int(v.p)*pow(int(v.q),-1,p)%p
    X1=F(X)
    p5=F(X*sum(red(c)*(1-X)**i for i,c in enumerate(
          H*s.Matrix([s.Rational(1-d,3*a),1,2*a,s.Rational(10,3)*a*a,5*a**3]))))
    assert int(p5.nth(1))%p==18
    q=p5.exquo(X1)
    TD=F(D(X))
    Jp=F(sum(int(p5.nth(i))*pow(i+1,-1,p)*X**(i+1) for i in range(6)))
    J0=Jp.exquo(X1)
    G=(1-f)%p
    zeta=int(Jp.eval(G))*pow(int((X1*TD).eval(G))%p,-1,p)%p
    assert zeta==14
    R=J0-zeta*TD
    basis=[[u.nth(i) for i in range(6)] for u in [q,X1*q,TD,J0]]
    piv,cov=null_mod(basis,p,6)
    assert len(piv)==4
    ker=F(R.as_expr()*q.as_expr().subs(X,E)-R.as_expr().subs(X,E)*q.as_expr(),(X,E)).exquo(F(X-E,(X,E)))
    assert all(sum(int(c)*pow(i+2,-1,p)*u[i+1] for (i,j),c in ker.terms() if j==4)%p==0 for u in cov)
    b=[F(sum(int(c)*pow(i+2,-1,p)*E**j*u[i+1] for (i,j),c in ker.terms()),E) for u in cov]
    assert b==[F(-E**3-E**2+9*E-1,E),F(-11*E**3+2*E**2+10*E-1,E)]
    assert b[0].gcd(b[1]).degree()==0
    print("simple p=23, a=4, f=10, d=20; two actual early cubics have gcd one",flush=True)

if __name__=="__main__":
    exceptional_fibres()
    ci=integer_residual()
    certify_degree(ci,[[1289,[1,3,7,17,19,547]],[1291,[34,42,236,282]]])
    early_gate(*simple_place(ci))
