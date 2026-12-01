"""Pure mixed-horizon degeneracies for movable r-last."""
from pathlib import Path
from importlib.util import spec_from_file_location,module_from_spec
from math import prod
from flint import fmpz_poly,fmpq_poly,fmpq,nmod_poly,fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
from itertools import permutations
from math import lcm
import sympy as S
SEED=Path(__file__).resolve().parent.parent/'erk12-twenty-f8-movable-old-r-third'/'verify.py'
sp=spec_from_file_location('third',SEED);u=module_from_spec(sp);sp.loader.exec_module(u)
p,s,q,X=u.p,u.s,u.t,u.X
G,H,I=u.G,u.G4,u.I
L,C=u.equations()
b0=s*G(s); b1=p*G(p)
h=X*(X-1)*(X-p)*(X-s)
pr=[I(X**j*h)for j in range(2)]
Pj=[b0*h.subs(X,p)-b1*h.subs(X,s)for h in pr]
Qj=[b0*h.subs(X,q)-q*G(q)*h.subs(X,s)for h in pr]
a=S.cancel((Pj[0]*Qj[1]-Pj[1]*Qj[0])/
    (p*s*s*q*(p-s)*(q-p)*(q-s)*G(s)))
assert a.is_polynomial(p,s,q)
H1=u.bivar(u.fm(a.subs(q,1)))
assert H1.degrees()==(5,5) and L.gcd(H1).degrees()==(0,0)

b=[u.fm(S.cancel((q*G(q)*h.subs(X,p)-p*G(p)*h.subs(X,q))/
    (p*q*(q-p))))for h in pr]
assert [x.degrees()for x in b]==[(4,5,1),(4,5,1)]
d=S.cancel((H(p)*G(s)-H(s)*G(p))/(s-p))
N=d*(X-p)*G(X)+G(s)*(G(p)*H(X)-H(p)*G(X))
M=u.fm(S.cancel(N.subs(X,q)/((q-p)*(q-s))))

def masks(K,p,s,data,mode):
 P,X,G,M=data
 Z=K(0)
 roots=[r for r,m in M.roots()]
 assert len(roots)==4 and all(not G(r).is_zero()for r in roots)
 g=G(1)
 I=lambda h:P([Z]+[v/(i+1)for i,v in enumerate(h.coeffs())])
 hh=X*(X-1)*(X-p)*(X-s)
 i0,i1=I(hh),I(hh*X)
 axes=lambda x:(i0(x)/(x*G(x)),i1(x)/(x*G(x)))
 s0,s1=axes(s);p0,p1=axes(p);o0,o1=i0(1)/g,i1(1)/g
 A=p0-s0;B=p1-s1
 if mode=='a1' and not (A*(o1-s1)-B*(o0-s0)).is_zero():return 0,0
 r=1-s
 def J(x):return x**5/5-r*x**4/2+r*r*x**3/3
 n=0;e=0
 for q in roots:
  q0,q1=axes(q)
  if mode=='a1':
   if not (A*(q1-s1)-B*(q0-s0)).is_zero():continue
  elif q0!=p0 or q1!=p1:continue
  n+=1
  zs=[1-u for u in roots if u!=q]
  for l,t in permutations(zs,2):
   if (G(l)*(J(t)-t*t*(t-r)**2*(t-l))-G(t)*J(l)).is_zero():e+=1
 return n,e
def test(ss,k,da,db,a,b,mode):
 assert a.degree()==da or b.degree()==db
 g=a.gcd(b)
 if g.degree()==0:return 'empty',
 entries=[]
 a0,fs=g.factor()
 assert g==a0*prod((f**m for f,m in fs),start=nmod_poly([1],k))
 for fac,m in fs:
   d=fac.degree();fc=[int(v)for v in fac.coeffs()]
   K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(k)(fc),var='xx')
   u0=K.gen();va=u.high_at(K,u0,K(ss))
   assert not isinstance(va[0],str)
   j=lcm(*(F.degree()for F,m in va[-1].factor()[1]))
   if j>1:
      K=fq_default_ctx(k,degree=d*j,var='yy')
      roots=fq_default_poly_ctx(K)(fc).roots();assert len(roots)==d
      u0=roots[0][0];va=u.high_at(K,u0,K(ss))
      assert not isinstance(va[0],str),va
   n,e=masks(K,u0,K(ss),va,mode)
   assert e==0
   entries.append((d,j,n,e))
 return tuple(entries),g.degree()


def proj(A,B):
    R=A.resultant(B,'t')
    c,ff=R.factor()
    assert R==c*prod(f**m for f,m in ff)
    guard=u.fm(p*G(p))
    return sorted([(u.bivar(f),m)for f,m in ff if guard%f],key=lambda x:x[0].degrees())

bb=proj(b[0],b[1])
bm=proj(b[0],M)
assert [(f.degrees(),m)for f,m in bb]==[((5,0),1),((12,8),1)]
assert [(f.degrees(),m)for f,m in bm]==[((16,20),1)]
pairs=[(L,H1,'a1'),(bm[0][0],bb[0][0],'b0'),(bm[0][0],bb[1][0],'b1')]
cases=[
    {
      160:((13,19,23),37,34,((1,1,1,0),)),
      40:((13,17,19),17,15,('endpoint',5)),
      8:((13,19,41),23,8,((1,4,4,0),)),
      5:((19,),13,12,()),
    },
    {
      20:((13,19),13,11,('collision',12)),
      80:((19,31),13,8,((1,3,0,0),)),
    },
    {
      80:((13,17,19,37),41,10,((1,3,1,0),)),
      288:((13,17,19,29),31,18,((1,2,0,0),)),
    },
]
tables=[((160,1),(40,1),(8,4),(5,8),(1,32)),((20,1),(80,1)),((80,1),(288,1))]
for (A,B,tag),want,cens in zip(pairs,tables,cases):
    R=u.resultant(A,B)
    fs=u.factors(R)
    assert sorted((g.degree(),m)for g,m in fs)==sorted(want)
    assert R.degree()==sum(g*m for g,m in want)
    live=[f for f,m in fs if f!=fmpz_poly([0,1])]
    assert set(g.degree()for g in live)==set(cens)
    for J in live:
        d0=J.degree()
        pri,k,sl,goal=cens[d0]
        u.irred(J,pri)
        u.root_guard(J,k,sl)
        if goal and isinstance(goal[0],str):
            cid,pl=goal
            Gd=u.bivar(u.fm(N.subs(X,1) if cid=='endpoint' else S.diff(N,X).subs(X,p)))
            assert not (u.resultant(B,Gd)%J)
            aa,bb,cd=[u.at(f,sl,k)for f in (A,B,Gd)]
            assert bb.degree()==B.degrees()[0] and bb.gcd(bb.derivative()).degree()==0
            named=nmod_poly([-pl,1],k)
            assert aa.gcd(bb)==named and bb.gcd(cd)==named
        else:
            def make(G):
                a,exp=u.saturated(G,fmpq_poly(J.coeffs()))
                c=[v(fmpq(sl))for v in a]
                b=nmod_poly([int(q.numerator%k)*pow(int(q.denominator%k),-1,k)%k for q in c],k)
                return b,len(a)-1,exp
            aa,ad,e1=make(A);bb,bd,e2=make(B)
            assert (e1,e2)==(((0,0,4),(0,0,1)) if d0==5 else ((0,0,0),(0,0,0)))
            out=test(sl,k,ad,bd,aa,bb,tag)
            assert out==(goal,1) if goal else out==('empty',)
        print(tag,'degree',d0,'place',(k,sl),'closure',goal if goal else 'saturated p gcd one')
# Universal two-row identities on the actual two-dimensional test space.
u0,u1,v0,v1,w0,w1,Lambda,Mu=S.symbols('u0 u1 v0 v1 w0 w1 lambda mu')
ur,vr,wr=[S.Matrix([x,y])for x,y in ((u0,u1),(v0,v1),(w0,w1))]
det=lambda a,b:S.Matrix.hstack(a,b).det()
D,A,B=det(ur,vr),det(ur,wr),det(wr,vr)
F=det(ur-wr,vr-wr)
assert S.expand(F-D+A+B)==0
assert S.factor(det((1+Lambda)*ur-wr,(1+Lambda)*vr-wr)-(1+Lambda)*(F+Lambda*D))==0
assert S.expand(det(ur+Mu*wr,vr)-D-Mu*B)==0
assert all(S.expand(t)==0 for t in B*ur-D*wr+A*vr)
print('PASS: no simultaneous pure-determinant degeneracy at last or penultimate truthful old site')
