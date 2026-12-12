#!/usr/bin/env python3
import sympy as sp

def symbolic():
 S,r,y,k=sp.symbols('S r y k')
 x,v=sp.symbols('x v')
 Q=sp.Rational
 X=[1,2,2,S,S]
 V=[1,-4,0,S*S*(2-S),0]
 W=[0,0,-Q(4,3),S*S*(S-1)*(3*S-7)/3,-S**3*(3*S*S-15*S+20)/12]
 base=lambda x,v:sp.Matrix([x,x*x,x**3,v,x**4+Q(1,5)*(x-1)*v])
 rhs=lambda x,v:sp.Matrix([Q(1,2)*(x*x-v),Q(1,3)*(x**3-v),Q(1,4)*(x**4+(x-2)*v),(1-x)*v,Q(1,5)*(x**5+v*(x*x+x-3))])
 Vraw=lambda x:x*x*(2-x)+(x-1)*(x-S)*((x-2)*k-4/(2-S))
 J=lambda x:(x-1)*(x-2)*(x-S)
 Mi=sp.Matrix.hstack(*(base(a,b)for a,b in zip(X,V))).inv()
 wc=sp.Matrix([[(a-1)*v for a,v in zip(X,V)]])*Mi
 W0=lambda x,v:sp.cancel((wc*rhs(x,v))[0])
 Ns=[];Es=[]
 for i,(f,fr) in enumerate(zip(([x**5 for x in X],[x*x*v for x,v in zip(X,V)],W),
                              (r**5,r*r*Vraw(r),W0(r,Vraw(r))))):
  fc=sp.Matrix([f])*Mi
  sf=lambda a:Q(1,6)*a**6 if i==0 else 0
  F=lambda a,v:sp.cancel((fc*rhs(a,v))[0]-sf(a))
  L2=F(2,0)/W[2];LS=F(S,0)/W[4]
  L=lambda a:sp.cancel(((S-a)*L2+(a-2)*LS)/(S-2))
  pi=sp.interpolate([(a,sp.cancel((F(a,b)-w*L(a))/b))for a,b,w in zip((1,2,S),(1,-4,V[3]),(0,0,W[3]))],x)
  D=sp.cancel((F(x,Vraw(x))-W0(x,Vraw(x))*L(x)-Vraw(x)*pi)/J(x))
  assert all(z not in sp.denom(D).free_symbols for z in [x,k])
  N=sp.cancel((D.subs(x,y)*Vraw(r)-D.subs(x,r)*Vraw(y))/(y-r))
  E=sp.cancel((fr-(fc*base(r,Vraw(r)))[0]-((r-1)*Vraw(r)-(wc*base(r,Vraw(r)))[0])*L(y))/J(r))
  assert all(z not in sp.denom(N).free_symbols for z in [r,y,k])
  assert all(z not in sp.denom(E).free_symbols for z in [r,y,k])
  assert sp.degree(N,y)<=2 and sp.degree(N,k)<=2 and sp.degree(E,y)<=1 and sp.degree(E,k)<=1
  Ns.append(N);Es.append(E)
 n2=[sp.Poly(n,k).nth(2)for n in Ns]
 e1=[sp.Poly(e,k).nth(1)for e in Es]
 for i,j in [(0,1),(0,2),(1,2)]:
  H=sp.cancel(n2[i]*e1[j]-n2[j]*e1[i])
  assert all(sp.cancel(H.subs(y,z))==0 for z in (2,S))
 E0=-r*(-3*S**3-3*S*S*r+5*S*S*y+11*S*S+15*S*r-20*S*y-10*S-20*r+20*y)/(3*S*S-15*S+20)
 assert sp.cancel(Es[0]-E0)==0
 assert sp.cancel(Es[1].subs(r,0)+Vraw(0))==0
 Xi=9*S**3-39*S*S+50*S-12
 Pu=(9*S**4-51*S**3+98*S*S-68*S+8)*y*y+(-18*S**4+66*S**3-36*S*S-80*S+48)*y+(36*S**4-156*S**3+200*S*S-48*S)
 assert sp.cancel(Ns[0].subs(r,0)/Vraw(0)-(-Xi*(y-S)*(y-2)*k+Pu/(S-2))/(12*(3*S*S-15*S+20)))==0
 print("corrected normalized raw-nine residuals, leading cancellations, and zero-clock quadratic: exact")

from itertools import permutations,combinations
from collections import Counter
from math import prod
from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx, nmod_mat

def zero_clock(prime):
 Fp=fmpz_mod_poly_ctx(prime)
 D5=Fp([-1,20,-120,300,-330,132])
 labels=sorted(int(x)for x,m in D5.roots()if m==1)
 if len(labels)!=5:return
 K=fq_default_ctx(prime,2,'j');C=fq_default_poly_ctx(K)
 X=C([K(0),K(1)]);one=K(1)
 iv=lambda x:pow(int(x)%prime,-1,prime)
 dot=lambda a,b:sum(x*y for x,y in zip(a,b))
 cross=lambda a,b:[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]]
 base=lambda x,v:[x,x*x,x**3,v,x**4+(x-1)*v*iv(5)]
 rhs=lambda x,v:[(x*x-v)*iv(2),(x**3-v)*iv(3),(x**4+(x-2)*v)*iv(4),(1-x)*v,(x**5+v*(x*x+x-3))*iv(5)]
 FF=lambda z:z*(132*z**5-330*z**4+300*z**3-120*z**2+20*z-1)
 def rank(MA):
  a=[list(row)for row in MA]
  k=0
  for j in range(len(a[0])):
   pivot=next((l for l in range(k,len(a))if a[l][j]!=0),None)
   if pivot is None:continue
   a[k],a[pivot]=a[pivot],a[k]
   for i in range(k+1,len(a)):
    if a[i][j]!=0:
     w=a[i][j]/a[k][j]
     a[i]=[u-w*v for u,v in zip(a[i],a[k])]
   k+=1
   if k==len(a):break
  return k
 tally=Counter();bad=[]
 for c5,c7 in permutations(labels,2):
  t=c5*iv(2)%prime;S=2*c7*iv(c5)%prime
  if S in [0,1,2] or (3*S*S-15*S+20)%prime==0:bad.append((c5,c7,"scale"));continue
  m0=K(FF(t)*iv(S-1))
  if m0==0:bad.append((c5,c7,"m0=0"));continue
  q,rem=divmod(FF(X*t),X*(X-2)*(X-S))
  assert rem==0
  val=q/m0
  A=X*X*(2-X)-4*iv(2-S)*(X-1)*(X-S)
  kn,rem=divmod(val-A,X-1);assert rem==0
  Xi=9*S**3-39*S*S+50*S-12
  P=((9*S**4-51*S**3+98*S*S-68*S+8)*X*X+(-18*S**4+66*S**3-36*S*S-80*S+48)*X+
     (36*S**4-156*S**3+200*S*S-48*S))-(S-2)*Xi*kn
  old=X*(X-1)*(X-2)*(X-S)
  if P.degree()!=2 or P.gcd(old).degree()!=0 or P.gcd(P.derivative()).degree()!=0:
   bad.append((c5,c7,"quadratic guard",P.degree(),str(P.gcd(old)),str(P.gcd(P.derivative()))));continue
  ys=P.roots();assert len(ys)==2
  oldX=[1,2,2,S,S]
  oldV=[1,-4,0,S*S*(2-S)%prime,0]
  oldW=[0,0,-4*iv(3)%prime,S*S*(S-1)*(3*S-7)*iv(3)%prime,-S**3*(3*S*S-15*S+20)*iv(12)%prime]
  Mi=nmod_mat([[base(a,b)[i]for a,b in zip(oldX,oldV)]for i in range(5)],prime).inv()
  coef=lambda row:[sum(row[i]*int(Mi[i,j])for i in range(5))%prime for j in range(5)]
  wc=coef([(a-1)*b for a,b in zip(oldX,oldV)])
  fs=[coef([a**5 for a in oldX]),coef([a*a*b for a,b in zip(oldX,oldV)]),coef(oldW)]
  def wf(i,z):
   scalar=lambda z:z**6*iv(6) if i==0 else 0
   L2=(dot(fs[i],rhs(2,0))-scalar(2))*iv(oldW[2])%prime
   LS=(dot(fs[i],rhs(S,0))-scalar(S))*iv(oldW[4])%prime
   return ((S-z)*L2+(z-2)*LS)*iv(S-2)
  for y,m in ys:
   assert m==1
   k=kn(y)/((y-2)*(y-S))
   Vr=-2*S*k+4*iv(S-2)*S
   Vy=val(y)
   if Vr==0 or Vy==0:
    bad.append((c5,c7,"v guard",str(y),str(Vr),str(Vy)));continue
   W8=dot(wc,rhs(K(0),Vr))
   ws=[K(0),K(0),K(oldW[3]),W8]
   xs=list(map(K,[1,2,S,0]));vs=list(map(K,[1,-4,oldV[3]]))+[Vr]
   def lag(vals):
    return sum((z*prod((X-b)/(a-b)for b in xs if b!=a) for a,z in zip(xs,vals)),C([]))
   bc=base(K(0),Vr);delta=-Vr-dot(wc,bc)
   checks=[];er=[];Pifs=[]
   for i,(f,f8)in enumerate(zip(fs,[K(0),K(0),W8])):
    scalar=lambda z:z**6*iv(6) if i==0 else K(0)
    pi=lag([(dot(f,rhs(a,b))-scalar(a)-w*wf(i,a))/b for a,b,w in zip(xs,vs,ws)])
    Pifs.append(pi)
    wy=dot(wc,rhs(y,Vy))
    checks.append(dot(f,rhs(y,Vy))-scalar(y)-wy*wf(i,y)-Vy*pi(y))
    er.append(f8-dot(f,bc)-delta*wf(i,y))
   assert er[0]==0 and checks[0]==0
   if all(e==0 for e in er):
    if any(c!=0 for c in checks):tally["raw9 already fails"]+=1;continue
    bad.append((c5,c7,"tau rank",str(y)));continue
   i=next(i for i,e in enumerate(er)if e!=0)
   tau=-checks[i]/er[i]
   if any(c+tau*e!=0 for c,e in zip(checks,er)):
    tally["raw9 already fails"]+=1;continue
   W9=dot(wc,rhs(y,Vy))+tau*delta
   dc=base(y,Vy);delta9=(y-1)*Vy-dot(wc,dc)
   X0=list(map(K,oldX))+[K(0),y]
   V0=list(map(K,oldV))+[Vr,Vy]
   WW=list(map(K,oldW))+[W8,W9]
   p_inputs=list(zip(*(base(a,b)for a,b in zip(X0,V0))))
   p_driver=[(a-1)*b for a,b in zip(X0,V0)]
   f_rows=[[a**5 for a in X0],[a*a*b for a,b in zip(X0,V0)],WW]
   def paid(b0):
    return [sum(int(Mi[i,j])*b0[j]for j in range(5))for i in range(5)]
   NN=[paid(rhs(X0[i],V0[i]))+[K(0),K(0)]for i in range(6)]
   NN.append([a-tau*b for a,b in zip(paid(rhs(y,Vy)),paid(bc))]+[tau,K(0)])
   assert all(NN[i][j]==0 for i in range(7)for j in range(i,7))
   assert all(dot(NN[i],p_driver)==WW[i]for i in range(7))
   for i,(ff,pi)in enumerate(zip(f_rows,Pifs)):
    assert dot(NN[6],ff)==(y**6*iv(6)if i==0 else K(0))+Vy*pi(y)+W9*wf(i,y)
   def augmented(z,v):
    ans=[list(p)+[q] for p,q in zip(p_inputs,rhs(z,v))]
    for i,(f,pi) in enumerate(zip(f_rows,Pifs)):
     l=wf(i,z); scalar=z**6*iv(6) if i==0 else K(0)
     ans.append([a-l*b for a,b in zip(f,p_driver)]+[scalar+v*pi(z)])
    return ans

   for w in [0]+[2*c*iv(c5)%prime for c in labels]:
    D=[];E8=[];E9=[]
    for i,(f,f8,f9)in enumerate(zip(fs,[K(0),K(0),W8],[y**5,y*y*Vy,W9])):
     sc=K(w)**6*iv(6)if i==0 else K(0)
     L=wf(i,K(w))
     D.append(dot(f,rhs(K(w),K(0)))-sc-dot(wc,rhs(K(w),K(0)))*L)
     E8.append(f8-dot(f,bc)-delta*L)
     E9.append(f9-dot(f,dc)-delta9*L)
    ce=cross(E8,E9)
    dm=augmented(K(w),K(0))
    if w in (0,2,S):
     assert any(z!=0 for z in ce) and rank([row[:-1]for row in dm])==7
     tally["repeat10"]+=1
    else:
     assert dot(D,ce)!=0 and rank(dm)==8
     tally["new10"]+=1
   Vf=(A+k*(X-1)*(X-2)*(X-S))
   Mf=m0*X*(X-2)*(X-S)
   ys0=[K(0),K(1),K(2),K(S),y]
   raw,rem=divmod(FF(t*X)-Vf*Mf,prod(X-a for a in ys0))
   assert rem==0
   if raw.degree()!=1 or any(raw(z0)==0 for z0 in ys0) or raw.gcd(Vf).degree()!=0:
    bad.append((c5,c7,str(y),"raw10 guard",raw.degree(),str(raw.gcd(Vf))))
    continue
   z0=-raw[0]/raw[1]
   for z in ys0+[z0]:
    vv=Vf(z)
    assert vv!=0
    D=[];E8=[];E9=[]
    for i,(f,f8,f9,pi)in enumerate(zip(fs,[K(0),K(0),W8],[y**5,y*y*Vy,W9],Pifs)):
     sc=z**6*iv(6)if i==0 else K(0)
     L=wf(i,z)
     D.append(dot(f,rhs(z,vv))-sc-dot(wc,rhs(z,vv))*L-vv*pi(z))
     E8.append(f8-dot(f,bc)-delta*L)
     E9.append(f9-dot(f,dc)-delta9*L)
    cc=cross(E8,E9)
    dm=augmented(z,vv)
    if z in ys0:
     assert any(w!=0 for w in cc) and rank([row[:-1]for row in dm])==7
     tally["raw10 repeat"]+=1
    else:
     assert dot(D,cc)!=0 and rank(dm)==8
     tally["raw10 new"]+=1
 assert labels==[256,464,805,1146,1354]
 assert not bad,bad
 assert dict(tally)=={'repeat10':120,'new10':120,'raw10 repeat':200,'raw10 new':40}
 print("zero eighth clock: 40 recovered ninth-row candidates; 240 zero-V and 240 nonzero-V tenth-row attempts excluded")


from math import prod
from itertools import permutations
from flint import fmpz_mod_poly_ctx, fmpz_mod_mpoly_ctx, nmod_mat
prime=1609
Cp=fmpz_mod_poly_ctx(prime)
labels=sorted(int(x)for x,_ in Cp([-1,20,-120,300,-330,132]).roots())
pairs=list(permutations(labels,2))

def other_fixed(c5,c7):
 C=fmpz_mod_mpoly_ctx.get(("r","y","k"),ordering='degrevlex',modulus=prime)
 r,y,k=C.gens();one=C.constant(1)
 iv=lambda x:pow(int(x)%prime,-1,prime)
 dot=lambda a,b:sum(x*y for x,y in zip(a,b))
 div=lambda A,B:divmod(A,B)[0] if divmod(A,B)[1]==0 else (_ for _ in ()).throw(Exception(('nonzero rem',A.degrees(),B.degrees())))
 remove=lambda A,f:while_div(A,f)
 def while_div(A,f):
  if not A:return A
  while True:
   q,m=divmod(A,f)
   if m!=0:return A
   A=q
 S=2*c7*iv(c5)%prime
 X=[1,2,2,S,S];V=[1,-4,0,S*S*(2-S)%prime,0]
 W=[0,0,-4*iv(3)%prime,S*S*(S-1)*(3*S-7)*iv(3)%prime,-S**3*(3*S*S-15*S+20)*iv(12)%prime]
 base=lambda x,v:[x,x*x,x**3,v,x**4+(x-1)*v*iv(5)]
 rhs=lambda x,v:[(x*x-v)*iv(2),(x**3-v)*iv(3),(x**4+(x-2)*v)*iv(4),(1-x)*v,(x**5+v*(x*x+x-3))*iv(5)]
 Mi=nmod_mat([[base(x,v)[i]for x,v in zip(X,V)]for i in range(5)],prime).inv()
 fit=lambda row:[sum(row[i]*int(Mi[i,j]) for i in range(5))%prime for j in range(5)]
 wc=fit([(x-1)*v for x,v in zip(X,V)]); fs=[fit([x**5 for x in X]),fit([x*x*v for x,v in zip(X,V)]),fit(W)]
 Vraw=lambda x:x*x*(2-x)+(x-1)*(x-S)*((x-2)*k-4*iv(2-S))
 j=lambda x:(x-1)*(x-2)*(x-S)
 Vr=Vraw(r);Vy=Vraw(y)
 wr=dot(wc,rhs(r,Vr))
 Ns=[];Es=[]
 for i,(f,fr)in enumerate(zip(fs,[r**5,r*r*Vr,wr])):
  scalar=lambda z:z**6*iv(6) if i==0 else 0
  w2,ws=W[2],W[4]
  L2=(dot(f,rhs(2,0))-scalar(2))*iv(w2)%prime
  LS=(dot(f,rhs(S,0))-scalar(S))*iv(ws)%prime
  L=lambda z:((S-z)*L2+(z-2)*LS)*iv(S-2)
  q2=0
  for a,v,w0 in zip((1,2,S),(1,-4,V[3]),(0,0,W[3])):
   val=(dot(f,rhs(a,v))-scalar(a)-w0*L(a))*iv(v)%prime
   q2+=val*prod((y-b)*iv(a-b)for b in (1,2,S)if a!=b)
  FD=lambda x: div(dot(f,rhs(x,Vraw(x)))-scalar(x)-dot(wc,rhs(x,Vraw(x)))*L(x)-Vraw(x)*(q2 if x==y else q2.compose(r,r,k)),j(x))
  rr=FD(r);yy=FD(y)
  Ns.append(div(yy*Vr-rr*Vy,y-r))
  Es.append(div(fr-dot(f,base(r,Vr))-((r-1)*Vr-dot(wc,base(r,Vr)))*L(y),j(r)))
 M0=lambda x: x*(132*x**5-330*x**4+300*x**3-120*x*x+20*x-1)
 t=c5*iv(2)%prime
 b0=int(M0(t))*iv(S-1)
 SF=lambda x:div(M0(t*x),(x-2)*(x-S))

 totals=Counter()
 for cr in labels:
  if cr in (c5,c7):continue
  r0=2*cr*iv(c5)%prime
  assert r0 not in (0,1,2,S)
  # fixed roots 2,S,r0 of scaled actual M;
  # marker makes V(y) equal a fixed cubic Z(y).
  Kfac=int(M0(t))*iv((S-1)*(1-r0))%prime
  assert Kfac!=0
  Z=div(SF(y),y-r0)*iv(Kfac)
  anum=Vraw(y).compose(r,y,C.constant(0))
  kn=div(Z-anum,y-1)
  d=(y-2)*(y-S)
  def subK(E):
   E=E.compose(C.constant(r0),y,k)
   n=E.degrees()[2]
   return sum((int(v)*y**iy*kn**ik*d**(n-ik)for (ir,iy,ik),v in E.to_dict().items()),C.constant(0))
  fixed_cols=[subK(Ns[i]*Es[jj]-Ns[jj]*Es[i])for i,jj in [(0,1),(0,2),(1,2)]]
  cols=[div(z,y*(y-2)*(y-S))for z in fixed_cols]
  assert all(z.degrees()[1]==6 for z in cols)
  assert cols[0].gcd(cols[1]).gcd(cols[2]).degrees()==(0,0,0)
  e0=Es[0].compose(C.constant(r0),y,k)
  assert e0.degrees()[2]==0
  for z in (1,2,S,r0):
   assert e0.compose(r,C.constant(z),k)!=0
   totals['repeated9']+=1
  totals['unmatched9']+=1
 return totals


def main():
 symbolic()
 zero_clock(1609)
 tally=Counter()
 for c5,c7 in pairs:
  tally.update(other_fixed(c5,c7))
 assert dict(tally)=={"repeated9":240,"unmatched9":60}
 print("60 nonzero fixed eighth-clock cases: saturated sextic gcds and all 240 repeated ninth-clock checks pass")
 print("with zero marker and V7=0, the fourth nonzero cubic read is off the roots of F; ERK12 remains 19–20")


if __name__=="__main__":
 main()
