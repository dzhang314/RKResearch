#!/usr/bin/env python3
# Fixed shared a,b: original paired six/seven.
from sympy import QQ, GF, Poly, CRootOf, symbols, sqrt
from sympy.polys.rings import ring
from itertools import combinations
def paired(K,a,b,k,square=False):
 M,z,y=ring('z,y',K);L,x=ring('y',K)
 rat=lambda n,d=1:K(n)/K(d)
 def ff(x):return x*x*(2-x)
 def wh(x):return x*x*(x-1)*(3*x-7)*rat(1,3)
 def B(x,v):return [x,x*x,x**3,v,x**4+(x-1)*v*rat(1,5)]
 def g(x,v):return [(x*x-v)*rat(1,2),(x**3-v)*rat(1,3),(x**4+(x-2)*v)*rat(1,4),(1-x)*v,(x**5+v*(x*x+x-3))*rat(1,5)]
 def dot(a,b):return sum((x*y for x,y in zip(a,b)),M.zero)
 t=a/2;S=b/t
 d5=132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
 raw=(x*d5).exquo((x-a)*(x-b))
 n=sum((c*t**i[0]*x**i[0]for i,c in raw.items()),L.zero)
 n=n/n.evaluate(x,K.one)
 N=sum((c*y**i[0]for i,c in n.items()),M.zero)
 D=M.one if k==1 else (t*y-(a if k==2 else b))/(t-(a if k==2 else b))
 ps=[(rat(1),rat(1)),(rat(2),rat(-4)),(rat(2),rat(0)),(S,ff(S)),(S,rat(0))]
 hh=[rat(0),rat(0),rat(-4,3),wh(S),-S**3*(3*S*S-15*S+20)*rat(1,12)]
 vals=[B(a,b)for a,b in ps]
 # Independent first-four calculation at the virtual seventh, before solving
 # the five-donor system. This evaluates the actual driver input, not W.
 gg=g(S,rat(0))
 old=[[vals[j][i]for j in range(4)]+[gg[i]]for i in range(4)]
 for i in range(4):
  q=next(j for j in range(i,4)if old[j][i]!=K.zero)
  old[i],old[q]=old[q],old[i]
  iv=K.one/old[i][i];old[i]=[v*iv for v in old[i]]
  for j in range(4):
   if j!=i:old[j]=[v-old[j][i]*w for v,w in zip(old[j],old[i])]
 assert sum(((u-1)*v*old[i][-1] for i,(u,v) in enumerate(ps[:4])),K.zero)==hh[-1]
 IM=[[u[i]for u in vals]+[rat(i==j)for j in range(5)]for i in range(5)]
 for i in range(5):
  j0=next(j for j in range(i,5)if IM[j][i]!=K.zero);IM[i],IM[j0]=IM[j0],IM[i]
  iv=K.one/IM[i][i];IM[i]=[a*iv for a in IM[i]]
  for j in range(5):
   if j!=i:IM[j]=[x-IM[j][i]*y for x,y in zip(IM[j],IM[i])]
 IM=[r[5:]for r in IM]
 get=lambda L:[sum((L[i]*IM[i][j]for i in range(5)),K.zero)for j in range(5)]
 df=get([(a-1)*b for a,b in ps])
 W0=lambda x,v:dot(df,g(x,v))
 ev=lambda P:P.get((0,0),K.zero)
 assert all(ev(W0(M(a),M(b)))==v for (a,b),v in zip(ps,hh))
 ds=y*(y-1)*(y-2)*(y-S);N0=N.exquo(y)
 subs=lambda F:F(y,M.zero)*D+(F(y,M.one)-F(y,M.zero))*N
 NS=[];ES=[]
 for stage in range(3):
  target=[lambda x,v:x**5,lambda x,v:x*x*v,W0][stage]
  sf=[lambda x:x**6*rat(1,6),lambda x:x*0,lambda x:x*0][stage]
  oc=get([a**5 for a,b in ps] if stage==0 else [a*a*b for a,b in ps]if stage==1 else hh)
  I=lambda x,v:dot(oc,g(x,v))
  base=rat((-1,3,0)[stage])
  vv=(ev(I(M(S),M.zero))-sf(S))/hh[-1]
  slope=(vv-base)/(S-2)
  Lf=lambda X:base+slope*(X-2)
  anchors=(rat(1),rat(2),S);Va=(rat(1),rat(-4),ff(S))
  P=M.zero
  for a1,b1,W1 in zip(anchors,Va,[hh[0],hh[1],hh[3]]):
   value=(ev(I(M(a1),M(b1)))-sf(a1)-Lf(a1)*W1)/b1
   term=M(value)
   for c in anchors:
    if c!=a1:term=term*(y-c)/(a1-c)
   P+=term
  nF=subs(lambda x,v:I(x,v)-sf(x)-W0(x,v)*Lf(x)-v*P).exquo(ds)
  NA=(nF.compose(y,z)*N0-nF*N0.compose(y,z)).exquo(z-y)
  NS.append(NA)
  delta=subs(lambda x,v:(x-1)*v-dot(df,B(x,v)))
  extra=(subs(lambda x,v:target(x,v)-dot(oc,B(x,v)))-Lf(z)*delta).exquo(ds)
  ES.append(extra)
 MN=[NS[i]*ES[j]-NS[j]*ES[i]for i,j in combinations(range(3),2)]
 first=MN[0].resultant(MN[1])
 n0=L.from_dict({(i,):c for (k,i),c in N0.items()})
 d0=L.from_dict({(i,):c for (k,i),c in D.items()})
 first0=first.exquo(n0*n0*d0**5)
 return S,first,first0

from flint import fmpz_mod_mpoly_ctx,fmpz_mod_poly_ctx
from itertools import permutations,combinations
from collections import Counter
p=1697;U=fmpz_mod_poly_ctx(p);D5=U([-1,20,-120,300,-330,132]);RR=sorted(int(a) for a,m in D5.roots())
M=fmpz_mod_mpoly_ctx.get(('y','z'),p); y,z=M.gens()
def inv(n):return pow(int(n)%p,-1,p)
def ff(x):return x*x*(2-x)
def wh(x):return x*x*(x-1)*(3*x-7)*inv(3)
def B(x,v):return [x,x*x,x**3,v,x**4+(x-1)*v*inv(5)]
def g(x,v):return [(x*x-v)*inv(2),(x**3-v)*inv(3),(x**4+(x-2)*v)*inv(4),(1-x)*v,(x**5+v*(x*x+x-3))*inv(5)]
def gcds(L):
 P=L[0]
 for q in L[1:]:P=P.gcd(q)
 return P
def sod(P):return P.degrees()
def residue(a,b,k):
 t=a*inv(2)%p;S=b*inv(t)%p
 n=((U.gen()*D5)//((U.gen()-a)*(U.gen()-b))).compose(t*U.gen())
 N=M.from_dict({(i,0):int(c/n(1))for i,c in enumerate(n.coeffs())})
 D=M.constant(1) if k==1 else ((t*y-(a if k==2 else b))*inv(t-(a if k==2 else b)))
 ps=[(1,1),(2,-4),(2,0),(S,ff(S)%p),(S,0)]
 hh=[0,0,-4*inv(3)%p,wh(S)%p,-S**3*(3*S*S-15*S+20)*inv(12)%p]
 cols=[B(a,b)for a,b in ps]
 invm=[[u[i]%p for u in cols]+[int(i==j)for j in range(5)]for i in range(5)]
 for i in range(5):
  j0=next(j for j in range(i,5)if invm[j][i]);invm[i],invm[j0]=invm[j0],invm[i]
  v=inv(invm[i][i]);invm[i]=[a*v%p for a in invm[i]]
  for j in range(5):
   if j!=i:invm[j]=[(x-invm[j][i]*y)%p for x,y in zip(invm[j],invm[i])]
 invm=[row[5:]for row in invm]
 Ddot=lambda a,b:sum((x*y for x,y in zip(a,b)),M.constant(0))
 get=lambda L:[sum(L[i]*invm[i][j]for i in range(5))%p for j in range(5)]
 df=get([(a-1)*b%p for a,b in ps])
 W0=lambda x,v:Ddot(df,g(x,v))
 assert all(int(W0(M.constant(a),M.constant(b))(0,0))%p==ww for (a,b),ww in zip(ps,hh))
 # W0 matches both paired affine lines, including their virtual zero values.
 Xcut=y*(y-1)*(y-2)*(y-S);J0=(y-1)*(y-2)*(y-S);N0=N//y
 NS=[];ES=[]
 subs=lambda F:F(y,M.constant(0))*D+(F(y,M.constant(1))-F(y,M.constant(0)))*N
 for stage in range(3):
  target=[lambda x,v:x**5,lambda x,v:x*x*v,W0][stage]
  sf=[lambda x:x**6*inv(6),lambda x:x*0,lambda x:x*0][stage]
  oc=get([a**5%p for a,b in ps] if stage==0 else [a*a*b%p for a,b in ps]if stage==1 else hh)
  I=lambda x,v:Ddot(oc,g(x,v))
  base=(-1,3,0)[stage]
  Is=int(I(M.constant(S),M.constant(0))(0,0))
  vals=(Is-int(sf(S)))*inv(hh[-1])%p
  slope=(vals-base)*inv(S-2)%p
  Lf=lambda X:base+slope*(X-2)
  anchors=(1,2,S);Va=(1,-4,ff(S)%p)
  P=M.constant(0)
  for a1,b1 in zip(anchors,Va):
   vv=(int(I(M.constant(a1),M.constant(b1))(0,0))-sf(a1)-((base+slope*(a1-2))*hh[{1:0,2:1,S:3}[a1]]))*inv(b1)%p
   aa=M.constant(vv)
   for q in anchors:
    if q!=a1:aa=aa*(y-q)*inv(a1-q)
   P+=aa
  nf=subs(lambda x,v:I(x,v)-sf(x)-W0(x,v)*Lf(x)-v*P)
  nf,r=divmod(nf,Xcut);assert r==0
  nf_y=nf.compose(y,z);nf_z=nf.compose(z,y);N0z=N0.compose(z,y)
  nn,r=divmod(nf_z*N0-nf_y*N0z,z-y);assert r==0
  NS.append(nn)
  delta=subs(lambda x,v:(x-1)*v-Ddot(df,B(x,v)))
  ef=subs(lambda x,v:target(x,v)-Ddot(oc,B(x,v)))-Lf(z)*delta
  ef,r=divmod(ef,Xcut);assert r==0;ES.append(ef)
 Udriver,r=divmod(delta,Xcut);assert r==0
 wN=subs(W0)
 R0=M.constant(0)
 for a1,v1 in zip((0,1,2,S),(0,1,-4,ff(S)%p)):
  rr=M.constant(v1)
  for b1 in (0,1,2,S):
   if b1!=a1:rr=rr*(y-b1)*inv(a1-b1)
  R0+=rr
 R1=y*(y-1)*(y-2)*(3*wh(S)*inv(2*ff(S)*(S-1)*(S-2)))
 cc,rr=divmod(N*N-N*D*R0,y*y*(y-1));assert rr==0
 kk,rr=divmod(N*D*R1-3*inv(2)*y*D*wN,y*y*(y-1));assert rr==0
 ccz=cc.compose(z,y);kkz=kk.compose(z,y);Dz=D.compose(z,y)
 nq,rr=divmod(ccz*kk-cc*kkz,z-y);assert rr==0
 nq=nq*N0
 eq=3*inv(2)*cc*(z-2)*(z-S)*Dz*Udriver
 gx=[]
 for at in (2,S):
  vv=[e.compose(y,M.constant(at))for e in ES]
  gx.append((gcds(vv).degrees(),max(q.degrees()[0]for q in vv)))
 MN=[NS[i]*ES[j]-NS[j]*ES[i]for i,j in combinations(range(3),2)]
 gr=gcds(MN); assert gr.degrees()==(0,0) and all(q.degrees()[1]==3 for q in MN)
 proj=[MN[i].resultant(MN[j],1)for i,j in combinations(range(3),2)]
 base,e=divmod(proj[0],N0*N0*D**5); assert e==0
 sg=base.gcd(proj[1]).gcd(proj[2])
 square=[nq*ee-nn*eq for nn,ee in zip(NS,ES)]
 lc=M.from_dict({(i,0):m for (i,j),m in MN[0].to_dict().items()if j==3})
 for sq in square:
  if sq!=0:
   sg=sg.gcd(MN[0].resultant(sq,1)*lc**(5-sq.degrees()[1]))
 return gx,base,sg

def red(v):
 assert int(v.denominator)%p!=0
 return int(v.numerator)*inv(v.denominator)%p

def phi(a,c):
 v=0
 for d in c.to_list():v=(v*a+red(d))%p
 return v

def vpol(T,a):
 return M.from_dict({(i,0):phi(a,c)for (i,),c in T.items()})

def go():
 r0=symbols('r');p4=Poly(33*r0**4-30*r0*r0+5,r0)
 assert p4.is_irreducible
 K4=QQ.algebraic_field(CRootOf(p4.as_expr(),2));A4=(1+K4.unit)/2
 a=sqrt((15-2*sqrt(15))/33);b=sqrt((15+2*sqrt(15))/33)
 K8=QQ.algebraic_field(a+2*b);assert K8.mod.degree()==8
 A8=(1+K8.from_sympy(a))/2;B8=(1+K8.from_sympy(b))/2
 mid=inv(2);others=[a for a in RR if a!=mid]
 assert RR==[216,337,849,1361,1482] and len(D5.roots())==5
 def lap(a,b):return (2*a-1)+2*(2*b-1)
 categories=[
 ('midpoint first',K4,K4(1)/2,A4,[(mid,b,2*b-1)for b in others]),
 ('midpoint second',K4,A4,K4(1)/2,[(a,mid,2*a-1)for a in others]),
 ('reflected',K4,A4,1-A4,[(a,(1-a)%p,2*a-1)for a in others]),
 ('cross',K8,A8,B8,[(a,b,lap(a,b))for a,b in permutations(others,2)if (a+b)%p!=1])]
 seen=[]
 for label,F,a,b,places in categories:
  for k in (1,2,3):
   S,P0,T=paired(F,a,b,k)
   assert P0.degree()==(18 if k==1 else 23) and T.degree()==12
   for aa,bb,t0 in places:
    v=0
    for c in F.mod.to_list():v=(v*t0+red(c))%p
    assert v==0 and phi(t0,a)==aa and phi(t0,b)==bb
    gt,base,sg=residue(aa,bb,k)
    assert gt==[((0,0),2),((0,0),2)]
    P=vpol(T,t0)
    assert P.degrees()==base.degrees()==(12,0)
    assert P*int(base.leading_coefficient())==base*int(P.leading_coefficient())
    assert sg.degrees()==(0,0)
    seen.append((aa,bb,k))
  print(f'{label}: {len(places)*3} exact fixed profiles, paired seventh excluded.',flush=True)
 assert len(seen)==60 and len(set(seen))==60
go()
