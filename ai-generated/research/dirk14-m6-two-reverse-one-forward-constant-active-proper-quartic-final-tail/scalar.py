#!/usr/bin/env python3
from math import isqrt
from itertools import combinations
from flint import fmpz_mod_mpoly_ctx,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
D=[1,-27,225,-825,1485,-1287,429]
L7=[-1,56,-756,4200,-11550,16632,-12012,3432]
assert [(i+1)*L7[i+1] for i in range(7)]==[56*c for c in D]

def rank(cols,n):
    arr=[list(rr) for rr in zip(*cols)]
    k=0
    for j in range(len(cols)):
        ii=next((i for i in range(k,n) if not arr[i][j].is_zero()),None)
        if ii is None:continue
        if ii!=k:arr[ii],arr[k]=arr[k],arr[ii]
        for i in range(k+1,n):
            a=arr[i][j]/arr[k][j]
            if not a.is_zero():arr[i]=[c-a*d for c,d in zip(arr[i],arr[k])]
        k+=1
        if k==n:return n
    return k

for p in (1237,202751,202987):
 assert all(p%i for i in range(2,isqrt(p)+1)) and (2*3*5*7*429)%p
 C=fmpz_mod_poly_ctx(p);X=C.gen();dp=C(D)
 roots=[a for a in range(p) if int(dp(a))==0]
 assert len(roots)==6 and 0 not in roots and 1 not in roots
 M=fmpz_mod_mpoly_ctx.get(("r","u"),modulus=p);r,u=M.gens()
 H=1+r*r-4*r;g=-r*(1+r);A=r**3*(2-r);W=3*g**4-4*(1+r)*g**3*H+6*r*g*g*H*H
 h=1+X*X-4*X;k=-X*(1+X);Y=X**3*(2-X);zz=3*k**4-4*(1+X)*k**3*h+6*X*k*k*h*h
 guard=[X**3*(X-2)**2*(X-1)*h**4,X**3*(X-1)*(2*X-1)**2*h**4,
        X**3*(X-1)*(X+1)]
 guardlate=X**12*(X-1)**14*(2*X-1)**8*(X-2)**4*(X+1)**2
 def pl(z):
  dd=z.to_dict(); return C([int(dd.get((i,0),0)) for i in range(z.degrees()[0]+1)])
 def factors(x):
  v,f=x.factor(); z=C([int(v)])
  for m,n in f:
   assert m.is_irreducible() and n>0
   z*=m**n
  assert z==x and sum(m.degree()*m1 for m,m1 in f)==x.degree()
  return f
 def prim(pol,a):
  return sum(int(c)*pow(a,i+2,p)*pow(i+2,-1,p) for i,c in enumerate(pol.coeffs()))%p
 failures=[];ct=[0]*4
 for a in roots:
  P=dp//(X-a);aa=prim(P,a)
  V=C([0]);weights={}
  for b in roots:
   if b==a:continue
   card=P//(X-b)
   d=(prim(card,a)-aa*pow(a-b,-1,p))%p
   weights[b]=d
   V+=card*((-d*prim(P,b)*pow(b,-1,p)*pow(int(card(b)),-1,p))%p)
  assert V.degree()==4 and V.gcd(V.derivative()).is_one()
  assert all(weights[b] and int(V(b))*b%p==(-weights[b]*prim(P,b))%p for b in weights)
  v=[int(c) for c in V.coeffs()]
  for th in roots:
   if th==a:continue
   Q=P//(X-th); assert Q*(X-a)*(X-th)==dp
   Qr=sum(int(c)*(1-X)**j for j,c in enumerate(Q.coeffs()))
   assert Qr*(X-(1-a))*(X-(1-th))==dp
   qc=[int(c) for c in Qr.coeffs()]
   WR0=C([0]);WR1=C([0]);grid=(X*X-X)*dp
   for b in roots:
    if b in (a,th):continue
    qcard=Q//(X-b);oc=grid//(X-b)
    bo=sum(int(c)*pow(j+1,-1,p) for j,c in enumerate(oc.coeffs()))*pow(int(oc(b)),-1,p)%p
    assert bo and bo*56*int(C(L7)(b))**2%p==1
    den=bo*int((P//(X-b))(b))*prim(P,b)%p
    assert den
    card=qcard*pow(den*int(qcard(b))%p,-1,p)
    WR0+=card;WR1+=b*card
   for b in roots:
    if b in (a,th):continue
    oc=grid//(X-b)
    b0=sum(int(c)*pow(j+1,-1,p) for j,c in enumerate(oc.coeffs()))*pow(int(oc(b)),-1,p)%p
    v0=b0*int((P//(X-b))(b))*prim(P,b)%p
    assert int(WR0(b))*v0%p==1 and int(WR1(b))*v0%p==b
   assert WR0.degree()<=3 and WR1.degree()<=3
   tr=1-th
   def tests(K,taps,i):
    T=fq_default_poly_ctx(K);x=T.gen()
    QT=T([int(c) for c in Q.coeffs()])
    A0=T([int(c) for c in WR0.coeffs()]); A1=T([int(c) for c in WR1.coeffs()])
    VT=T(v); monic=VT*(K(1)/VT[4])
    assert all(not t.is_zero() for t in taps)
    assert all(not (taps[j]-taps[k]).is_zero() for j in range(3) for k in range(j))
    if i is not None:assert taps[i]==K(tr)
    xs=[1-t for j,t in enumerate(taps) if j!=i]
    z=monic;tests=[]
    for m,n in combinations(xs,2):
     test=QT(m)*A1(n)-QT(n)*A1(m)-x*(QT(m)*A0(n)-QT(n)*A0(m))
     z=z.gcd(test); tests.append(test)
    images=[test*x**j%monic for test in tests for j in range(4)]
    cols=[[f[k] for k in range(4)] for f in images]
    assert (rank(cols,4)==4)==z.is_one()
    if not z.is_one():failures.append((a,th,i,z.degree(),K.degree(),[str(x) for x in z.coeffs()]))
   # Later theta: original exact R0 from the regular first-three equations.
   F=sum(c*u**j*((2*r-1)*r**j-A) for j,c in enumerate(qc))
   G=sum(c*u**j*((2*r-1)*g**j*H**(4-j)-W) for j,c in enumerate(qc))
   R0,rem=divmod(pl(F.resultant(G,"u")),guardlate)
   assert rem.is_zero() and R0.degree()==16
   for m,n in factors(R0):
    K=fq_default_ctx(modulus=m);r0=K.gen();T=fq_default_poly_ctx(K)
    H0=1+r0*r0-4*r0;g0=-r0*(1+r0); ar=r0**3*(2-r0)
    W0=3*g0**4-4*(1+r0)*g0**3*H0+6*r0*g0*g0*H0*H0
    f0=T([c*((2*r0-1)*r0**j-ar) for j,c in enumerate(qc)])
    f1=T([c*((2*r0-1)*g0**j*H0**(4-j)-W0) for j,c in enumerate(qc)])
    assert f0.degree()==4 and not H0.is_zero()
    beta=f0.gcd(f1)
    if beta.degree()!=1:failures.append((a,th,"late u",beta.degree(),m.degree()));continue
    uu=-beta[0]/beta[1]
    tests(K,[uu,r0*uu,g0*uu/H0],None);ct[3]+=1
   # Earlier theta, exact G_i ratios.
   ys=(h,X*h,k)
   for i,den in enumerate(ys):
    E=[sum(qc[j]*(tr*b)**j*den**(4-j) for j in range(5)) for b in ys]
    Gi=(zz*E[1]-Y*h**4*E[2],(2*X-1)*h**4*E[2]-zz*E[0],(2*X-1)*E[1]-Y*E[0])[i]
    N,rem=divmod(Gi,guard[i]);assert rem.is_zero() and N.degree()==(7,7,8)[i]
    for m,n in factors(N):
     K=fq_default_ctx(modulus=m);r0=K.gen();T=fq_default_poly_ctx(K)
     h0=1+r0*r0-4*r0;g0=-r0*(1+r0);a0=r0**3*(2-r0)
     W0=3*g0**4-4*(1+r0)*g0**3*h0+6*r0*g0*g0*h0*h0
     xy=(h0,r0*h0,g0); da=xy[i]
     if da.is_zero():failures.append((a,th,i,"den",K.degree()));continue
     taps=[tr*k0/da for k0 in xy];Qr=T(qc)
     tests(K,taps,i);ct[i]+=1
 assert not failures and all(ct)
 print(p,"30 grids: reflected ratio factor-field counts",ct,", pencil contact gcd and dimension-four ideal ranks agree",flush=True)
