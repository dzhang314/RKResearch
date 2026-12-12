#!/usr/bin/env python3
"""Physical-seven/physical-nine clean branch: exact original rows."""
from collections import Counter
from itertools import combinations, permutations
from math import prod

import sympy as sp
from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx, nmod_mat


def symbolic():
 S,x,v,R=sp.symbols("S x v R")
 q=sp.Rational
 X=[1,2,2,S]
 V=[1,-4,0,S*S*(2-S)]
 base=lambda x,v:sp.Matrix([x,x*x,x**3,v])
 rhs=lambda x,v:sp.Matrix([q(1,2)*(x*x-v),q(1,3)*(x**3-v),
                             q(1,4)*(x**4+(x-2)*v),(1-x)*v])
 M=sp.Matrix.hstack(*(base(z,w)for z,w in zip(X,V)))
 assert sp.factor(M.det())==-8*S*(S-2)*(S-1)
 Mi=M.inv()
 gc=sp.Matrix([[z**4+q(1,5)*(z-1)*w for z,w in zip(X,V)]])*Mi
 wc=sp.Matrix([[(z-1)*w for z,w in zip(X,V)]])*Mi
 W=lambda z,w:sp.factor((wc*rhs(z,w))[0])
 assert W(S,S*S*(2-S))==S*S*(S-1)*(3*S-7)/3 or sp.expand(W(S,S*S*(2-S))-S*S*(S-1)*(3*S-7)/3)==0
 assert sp.expand(W(S,0)+S**3*(3*S*S-15*S+20)/12)==0
 err=sp.factor((gc*rhs(x,v))[0]-(x**5+v*(x*x+x-3))/5)
 assert sp.cancel(err+(x-S)*(x-2)*(v+x**3-2*x*x)/5)==0
 # All actual early rows satisfy the paid fifth equation, which is
 # N(x^4+(x-1)V/5)=(x^5+V(x^2+x-3))/5.
 for z,w in zip(X,V):
  assert sp.cancel(err.subs({x:z,v:w}))==0
 defect=sp.factor(x**4+(x-1)*v/5-(gc*base(x,v))[0])
 assert sp.cancel(defect.subs({x:R,v:R*R*(2-R)})-4*R*(R-1)*(R-2)*(R-S)/5)==0
 assert sp.cancel(defect.subs({x:S,v:0})-S*S*(S-2)**2/5)==0
 # Original padded duplicate candidates at the first possible clean reads.
 expected=[[0,0,0,0],[q(4,3),q(1,3),0,0]]
 for z,es in zip([0,2],expected):
  assert all(sp.cancel(w-e)==0 for w,e in zip(Mi*rhs(z,0),es))
 print("original forward bases, normalized quintic and literal-seven/eight guards: exact")



def symbolic_stage9():
 S,x,r,v=sp.symbols("S x r v")
 q=sp.Rational
 X=[1,2,2,S,S]
 V=[1,-4,0,S*S*(2-S),0]
 W=[0,0,-q(4,3),S*S*(S-1)*(3*S-7)/3,-S**3*(3*S*S-15*S+20)/12]
 base=lambda x,v:sp.Matrix([x,x*x,x**3,v,x**4+q(1,5)*(x-1)*v])
 rhs=lambda x,v:sp.Matrix([q(1,2)*(x*x-v),q(1,3)*(x**3-v),q(1,4)*(x**4+(x-2)*v),
                            (1-x)*v,q(1,5)*(x**5+v*(x*x+x-3))])
 M=sp.Matrix.hstack(*(base(a,b)for a,b in zip(X,V)))
 assert sp.factor(M.det())==-8*S**3*(S-2)**3*(S-1)/5
 Mi=M.inv()
 wc=sp.Matrix([[(a-1)*b for a,b in zip(X,V)]])*Mi
 w=lambda a,b:sp.factor((wc*rhs(a,b))[0])
 FA=[];FB=[];DD=[]
 for f,ff,model in [([a**5 for a in X],r**5,x**6/6),
                    ([a*a*b for a,b in zip(X,V)],r*r*v,sp.S.Zero),
                    (W,w(r,v),sp.S.Zero)]:
  c=sp.Matrix([f])*Mi
  adv=lambda a,b:sp.factor((c*rhs(a,b))[0])
  L2=(adv(2,0)-model.subs(x,2))/W[2]
  LS=(adv(S,0)-model.subs(x,S))/W[4]
  L=((S-x)*L2+(x-2)*LS)/(S-2)
  E=sp.factor(ff-(c*base(r,v))[0]-((r-1)*v-(wc*base(r,v))[0])*L)
  C0=sp.factor(adv(x,0)-model-w(x,0)*L)
  assert all(sp.cancel(E.subs(r,z))==0 for z in (2,S))
  FA.append(sp.factor(E.subs(v,0)))
  FB.append(sp.factor(sp.diff(E,v)))
  DD.append(sp.factor(C0/(x*x*(x-S)*(x-2))))
 Gamma=(-9*S**3*x+18*S**3+6*S*S*x*x+21*S*S*x-66*S*S-18*S*x*x+8*S*x+60*S+8*x*x-20*x)
 det=sp.factor(sp.Matrix.hstack(sp.Matrix(DD),sp.Matrix(FA),sp.Matrix(FB)).det())
 goal=-5*r*(r-1)*(r-2)**2*(r-S)**2*(x-r)*Gamma/(12*(3*S*S-15*S+20))
 assert sp.cancel(det-goal)==0
 print("actual input residuals: exact squared old factors and linear new-clock condition")


def fixtures(prime,roots):
 Fq=fq_default_ctx(prime,2,'j')
 C=fq_default_poly_ctx(Fq);r=C([Fq(0),Fq(1)])
 iv=lambda x:pow(int(x)%prime,-1,prime)
 dot=lambda a,b:sum(x*y for x,y in zip(a,b))
 base=lambda x,v:[x,x*x,x**3,v,x**4+(x-1)*v*iv(5)]
 rhs=lambda x,v:[(x*x-v)*iv(2),(x**3-v)*iv(3),(x**4+(x-2)*v)*iv(4),(1-x)*v,(x**5+v*(x*x+x-3))*iv(5)]
 stats=Counter();bad=[];guards=Counter()
 for c5,c7,c9 in permutations(roots,3):
  S=2*c7*iv(c5)%prime;x=2*c9*iv(c5)%prime
  assert S not in [0,1,2] and (3*S*S-15*S+20)%prime
  X=[1,2,2,S,S]
  V=[1,-4,0,S*S*(2-S)%prime,0]
  W=[0,0,-4*iv(3)%prime,S*S*(S-1)*(3*S-7)*iv(3)%prime,-S**3*(3*S*S-15*S+20)*iv(12)%prime]
  mat=nmod_mat([[base(z,v)[i]for z,v in zip(X,V)]for i in range(5)],prime)
  Mi=mat.inv()
  coef=lambda row:[sum(row[i]*int(Mi[i,j]) for i in range(5))%prime for j in range(5)]
  wc=coef([(z-1)*v%prime for z,v in zip(X,V)])
  fs=[coef([z**5 for z in X]),coef([z*z*v for z,v in zip(X,V)]),coef(W)]
  roott=r*(r-1)*(r-2)**2*(r-S)**2
  def calibration(z):
   L=[];D=[]
   for i,f in enumerate(fs):
    scalar=lambda y:y**6*iv(6) if i==0 else 0
    v2=((dot(f,rhs(2,0))-scalar(2))*iv(W[2]))%prime
    vs=((dot(f,rhs(S,0))-scalar(S))*iv(W[4]))%prime
    line=((S-z)*v2+(z-2)*vs)*iv(S-2)%prime
    L.append(line)
    D.append(Fq((dot(f,rhs(z,0))-scalar(z)-dot(wc,rhs(z,0))*line)%prime))
   H=[];Wdev=[]
   for v in (0,1):
    xx=base(r,v);wr=dot(wc,rhs(r,v));wdev=(r-1)*v-dot(wc,xx)
    H.append([g-dot(f,xx)-wdev*l for g,f,l in zip((r**5,r*r*v,wr),fs,L)])
    Wdev.append(wdev)
   A=H[0];B=[y-z0 for y,z0 in zip(H[1],A)]
   return L,D,A,B,(Wdev[0],Wdev[1]-Wdev[0])
  L,D,A,B,Ws=calibration(x)
  def cross(a,b):return [a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]]
  def row(rr,v):
   b0=rhs(rr,v)
   return [sum(int(Mi[i,j])*b0[j] for j in range(5))for i in range(5)]
  def rank(mat0):
   mm=[list(rr)for rr in mat0]
   k=0
   for j in range(len(mm[0])):
    pivot=next((i for i in range(k,len(mm))if mm[i][j]!=0),None)
    if pivot is None:continue
    mm[k],mm[pivot]=mm[pivot],mm[k]
    for i in range(k+1,len(mm)):
     if mm[i][j]!=0:
      lam=mm[i][j]/mm[k][j]
      mm[i]=[u-lam*v for u,v in zip(mm[i],mm[k])]
    k+=1
    if k==len(mm):break
   return k
  # Separate exact rank checks on each of the three old possible clean clocks at physical9.
  if c9==next(z for z in roots if z not in (c5,c7)):
   for y in (0,2,S):
    LL,DD,AA,BB,_=calibration(y)
    assert DD==[Fq(0)]*3
    HD=[]
    for cf in cross(AA,BB):
     df,rm=divmod(cf,roott)
     assert rm==0 and df.degree()==1
     HD.append(df)
    assert HD[0].gcd(HD[1]).gcd(HD[2]).degree()==0
    assert any(k(0)!=0 for k in BB)
    stats["repeat9"]+=1
  f,rem=divmod(dot(D,cross(A,B)),roott)
  assert f.degree()==1 and rem==0 and f.gcd(roott).degree()==0 and f(x)==0
  assert f.gcd(f.derivative()).degree()==0 and any(d!=0 for d in D)
  assert any(z!=0 for z in cross(D,[bb(0)for bb in B]))
  assert len(f.roots())==1
  stats["new9"]+=1
  for rr,m in f.roots():
   assert m==1
   a=[y(rr)for y in A];b=[y(rr)for y in B]
   i,j=next((i,j)for i,j in combinations(range(3),2)if a[i]*b[j]-a[j]*b[i]!=0)
   g=a[i]*b[j]-a[j]*b[i]
   tau=(-D[i]*b[j]+D[j]*b[i])/g
   ze=(-a[i]*D[j]+a[j]*D[i])/g
   assert all(d+tau*w+ze*v==0 for d,w,v in zip(D,a,b))
   W9=Fq(dot(wc,rhs(x,0)))+tau*Ws[0](rr)+ze*Ws[1](rr)
   assert rr==x and tau!=0 and ze!=0
   V8=ze/tau;W8=dot(wc,rhs(rr,V8))
   xs0=list(map(Fq,X))+[rr,Fq(x)]
   vs0=list(map(Fq,V))+[V8,Fq(0)]
   ws0=list(map(Fq,W))+[W8,W9]
   inputs=list(zip(*(base(a,b)for a,b in zip(xs0,vs0))))
   wf=[(a-1)*b for a,b in zip(xs0,vs0)]
   reads=[[a**5 for a in xs0],[a*a*b for a,b in zip(xs0,vs0)],ws0]
   # Independent direct triangular check, with no donor-residual subtraction.
   Nold=[row(xs0[i],vs0[i])+[Fq(0),Fq(0)] for i in range(6)]
   paid8=base(rr,V8)
   rebate=[sum(int(Mi[i,j])*paid8[j] for j in range(5))for i in range(5)]
   Nold.append([a-tau*b for a,b in zip(row(Fq(x),Fq(0)),rebate)]+[tau,Fq(0)])
   assert all(Nold[i][j]==0 for i in range(7)for j in range(i,7))
   assert all(dot(Nold[i],wf)==ws0[i]for i in range(7))
   assert all(dot(Nold[6],f)==((xs0[6]**6*iv(6)if j==0 else Fq(0))+W9*L[j])
              for j,f in enumerate(reads))
   def direct_matrix(y,V,L,Pv):
    lower=[list(rrr)+[yy] for rrr,yy in zip(inputs,rhs(y,V))]
    for i,(f,l,pp) in enumerate(zip(reads,L,Pv)):
     lower.append([a-l*b for a,b in zip(f,wf)]+[(y**6*iv(6)if i==0 else Fq(0))+V*pp])
    return lower
   stats['r8']+=1
   for y in [0,2,S,x]+[2*z*iv(c5)%prime for z in roots if z not in [c5,c7,c9]]:
    L0,D0,A0,B0,_=calibration(y)
    u8=[tau*f(rr)+ze*g(rr)for f,g in zip(A0,B0)]
    xy=base(x,0)
    u9=[fv-dot(fc,xy)-(-dot(wc,xy))*ll for fv,fc,ll in zip((Fq(x)**5,Fq(0),W9),fs,L0)]
    c0=cross(u8,u9)
    dm=direct_matrix(Fq(y),Fq(0),[Fq(l)for l in L0],[Fq(0)]*3)
    if y in (0,2,S,x):
     assert any(a0!=0 for a0 in c0) and rank([z0[:-1]for z0 in dm])==7
     stats["repeat10"]+=1
    else:
     ex=dot(D0,c0)
     assert ex!=0 and rank(dm)==8
     stats["new10"]+=1
   if tau==0 or ze==0:
    guards[(tau==0,ze==0)]+=1;continue
   vr=ze/tau
   w8=dot(wc,rhs(rr,vr))
   xs=[Fq(1),Fq(2),Fq(S),rr]
   vs=[Fq(1),Fq(-4),Fq(S*S*(2-S)),vr]
   ww=[Fq(0),Fq(0),Fq(W[3]),w8]
   def lag(qs,ys):
    return sum((y*prod((r-z)/(x-z)for z in qs if z!=x) for x,y in zip(qs,ys)),C([]))
   F5=lambda X:X*(132*X**5-330*X**4+300*X**3-120*X*X+20*X-1)
   t0=Fq(c5)*Fq(iv(2))
   Vraw=lag(xs,vs)
   Marker=lag(xs,[F5(t0*x)/v for x,v in zip(xs,vs)])
   last,rem=divmod(F5(t0*r)-Vraw*Marker,prod(r-z for z in xs))
   assert rem==0
   if last.degree()!=2 or any(last(z)==0 for z in xs) or last.gcd(Vraw).degree()!=0 or last.gcd(last.derivative()).degree()!=0:
    guards[("last",last.degree(),tuple(int(last(z)!=0)for z in xs),last.gcd(Vraw).degree(),last.gcd(last.derivative()).degree())]+=1
    continue
   w2,rw7=Fq(W[2]),Fq(W[4])
   cuts=[]
   for i,fc in enumerate(fs):
    scalar=lambda y:y**6*iv(6) if i==0 else Fq(0)
    L2=(dot(fc,rhs(Fq(2),Fq(0)))-scalar(Fq(2)))/w2
    LS=(dot(fc,rhs(Fq(S),Fq(0)))-scalar(Fq(S)))/rw7
    Lf= (Fq(S)-r)*(L2*iv(S-2))+(r-2)*(LS*iv(S-2))
    pf=lag(xs,[(dot(fc,rhs(xx,v))-scalar(xx)-w*Lf(xx))/v for xx,v,w in zip(xs,vs,ww)])
    cuts.append((Lf,pf))
   for y in xs:
    lv=[ell(y)for ell,_ in cuts]
    dm=direct_matrix(y,Vraw(y),lv,[pp(y)for _,pp in cuts])
    assert rank([aa[:-1]for aa in dm])==7
    stats["repeat_raw10"]+=1
   zy=last.roots();assert len(zy)==2
   for y,m in zy:
    assert m==1
    vy=Vraw(y); assert vy!=0
    yy=rhs(y,vy)
    Wbase=dot(wc,yy)
    e8=base(rr,vr);e9=base(Fq(x),Fq(0))
    will8=(rr-1)*vr-dot(wc,e8);will9=-dot(wc,e9)
    v8=[rr**5,rr*rr*vr,w8];v9=[Fq(x)**5,Fq(0),W9]
    A8=[];A9=[];D10=[]
    for i,fc in enumerate(fs):
     ell,pp=cuts[i]
     ly=ell(y)
     D10.append(dot(fc,yy)-(y**6*iv(6)if i==0 else Fq(0))-vy*pp(y)-Wbase*ly)
     A8.append(v8[i]-dot(fc,e8)-will8*ly)
     A9.append(v9[i]-dot(fc,e9)-will9*ly)
    D0=dot(D10,cross(A8,A9))
    dm=direct_matrix(y,vy,[ell(y)for ell,_ in cuts],[pp(y)for _,pp in cuts])
    assert D0!=0 and rank(dm)==8
    stats["raw"]+=1
 return stats,bad,guards
def main():
 symbolic()
 symbolic_stage9()
 prime=1609
 C=fmpz_mod_poly_ctx(prime)
 D=C([-1,20,-120,300,-330,132])
 rs=sorted(int(x)for x,m in D.roots()if m==1)
 assert D.degree()==5 and rs==[256,464,805,1146,1354] and len({0,1,*rs})==7
 stats,bad,failures=fixtures(prime,rs)
 assert not bad and not failures,(bad,failures)
 assert dict(stats)=={'repeat9':60,'new9':60,'r8':60,'repeat10':240,'new10':120,'raw':120,'repeat_raw10':240}
 print("split prime 1609: 60 repeat-nine gates and 60 linearly reconstructed raw-eight prefixes")
 print("direct triangular rows verified; 240 old and 120 new clean-ten cases excluded")
 print("240 repeated raw-ten clocks give padded duplicates; all 120 fresh raw-ten candidates fail actual grade-six rank")
 print("zero marker with clean physical7 and clean physical9 excluded; unrestricted real ERK12 remains 19–20")


if __name__=="__main__":
 main()
