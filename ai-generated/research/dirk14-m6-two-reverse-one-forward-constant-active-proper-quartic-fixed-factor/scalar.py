#!/usr/bin/env python3
from math import isqrt
from flint import fmpz_mod_mpoly_ctx,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
D=[1,-27,225,-825,1485,-1287,429]
def full_mult(test,mod,x):
 cs=[test*x**j%mod for j in range(4)]
 M=[[c[i] for c in cs] for i in range(4)]
 for i in range(4):
  j=next((j for j in range(i,4) if not M[j][i].is_zero()),None)
  if j is None:return False
  if j!=i:M[i],M[j]=M[j],M[i]
  for j in range(i+1,4):
   w=M[j][i]/M[i][i]
   if not w.is_zero():M[j]=[a-w*b for a,b in zip(M[j],M[i])]
 return True

for p in (202751,202987):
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
   Q=P//(X-th);U=C([0])
   for b in roots:
    if b not in (a,th):
     card=Q//(X-b);U-=card*pow(weights[b]*int(card(b))%p,-1,p)
   assert all(int(U(b))*weights[b]%p==p-1 for b in weights if b!=th)
   qc=[int(c) for c in Q.coeffs()];Uc=[int(c) for c in U.coeffs()]
   def tests(K,taps,i,wa):
    T=fq_default_poly_ctx(K);x=T.gen()
    QT=T(qc);UT=T(Uc);VT=T(v); monic=VT*(K(1)/VT[4])
    qth=QT(th);uth=UT(th);vth=VT(th);Tth=K(prim(P,th))
    assert all(not z.is_zero() for z in (qth,vth,Tth))
    assert all(not t.is_zero() for t in taps)
    assert all(not (taps[j]-taps[k]).is_zero() for j in range(3) for k in range(j))
    if i is not None: assert taps[i]==K(th)
    for dz in (0,1):
     def det(k):
      vals=[]
      for j,z in enumerate(taps):
       if j!=i:
        first=QT(z)
        val=z**(k+1-dz)*UT(z)
       else:
        first=qth*vth*wa*th**dz
        val=(th**k)*(th*uth*vth*wa-Tth*(wa-qth))
       vals.append((first,z*first,val))
      (a0,a1,a2),(b0,b1,b2),(c0,c1,c2)=vals
      return a0*(b1*c2-b2*c1)-a1*(b0*c2-b2*c0)+a2*(b0*c1-b1*c0)
     if dz==0:
      test=det(1)-det(0)*x
     else:
      # Ordered pair norm, removing just the selected root by synthetic division.
      c0,c1,c2=det(0),det(1),det(2)
      p0=c2-c1*x; p1=-c1+c0*x
      test=T([0])
      q=[T([0])]*4
      q[3]=T([1])
      for j in range(2,-1,-1):q[j]=monic[j+1]+x*q[j+1]
      for j in range(4):test+=q[j]*(-p0)**j*p1**(3-j)
     g0=monic.gcd(test)
     assert full_mult(test,monic,x)==g0.is_one()
     if not g0.is_one():failures.append((a,th,i,dz,g0.degree(),K.degree()))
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
    tests(K,[uu,r0*uu,g0*uu/H0],None,None);ct[3]+=1
   # Earlier theta, exact G_i ratios.
   ys=(h,X*h,k)
   for i,den in enumerate(ys):
    E=[sum(qc[j]*(th*b)**j*den**(4-j) for j in range(5)) for b in ys]
    Gi=(zz*E[1]-Y*h**4*E[2],(2*X-1)*h**4*E[2]-zz*E[0],(2*X-1)*E[1]-Y*E[0])[i]
    N,rem=divmod(Gi,guard[i]);assert rem.is_zero() and N.degree()==(7,7,8)[i]
    for m,n in factors(N):
     K=fq_default_ctx(modulus=m);r0=K.gen();T=fq_default_poly_ctx(K)
     h0=1+r0*r0-4*r0;g0=-r0*(1+r0);a0=r0**3*(2-r0)
     W0=3*g0**4-4*(1+r0)*g0**3*h0+6*r0*g0*g0*h0*h0
     xy=(h0,r0*h0,g0); da=xy[i]
     if da.is_zero():failures.append((a,th,i,"den",K.degree()));continue
     taps=[th*k0/da for k0 in xy];Qr=T(qc)
     warr=(a0,2*r0-1,(2*r0-1)*h0**4)[i]
     assert not warr.is_zero()
     if i==0:wa=Qr(taps[1])*(2*r0-1)/a0
     elif i==1:wa=Qr(taps[0])*a0/(2*r0-1)
     else:wa=Qr(taps[0])*W0/((2*r0-1)*h0**4)
     tests(K,taps,i,wa);ct[i]+=1
 assert not failures
 print(p,"all 30 ordered grids; factor-field counts",ct,": linear and quadratic fixed-factor cases, gcd and independent dimension-four norms agree",flush=True)
