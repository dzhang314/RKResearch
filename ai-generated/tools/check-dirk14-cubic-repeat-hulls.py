"""Exact checks for DIRK14 fifth-origin repeat clocks.

SymPy isolates the scale roots over QQ. Floating-point roots only seed
brackets; the proof verifies each bracket and each tensor minor with
outward-rounded dyadic arithmetic. Requires sympy and mpmath; the optional --seventh run also uses NumPy.
"""
from itertools import combinations, permutations
from math import isqrt
from sys import argv
import sympy as s
import mpmath as mp
# All interval calculations are outward-rounded on one dyadic grid.
scale=1 << 512
class Box:
 def __init__(self,lo,hi): self.lo,self.hi=lo,hi
 def __add__(u,v):
  if not isinstance(v,Box): v=I(v)
  return Box(u.lo+v.lo,u.hi+v.hi)
 __radd__=__add__
 def __neg__(u): return Box(-u.hi,-u.lo)
 def __sub__(u,v): return u+-v
 def __rsub__(u,v): return v+-u
 def __mul__(u,v):
  if not isinstance(v,Box): v=I(v)
  z=[a*b for a in (u.lo,u.hi) for b in (v.lo,v.hi)]
  return Box(min(z)//scale,-(-max(z)//scale))
 __rmul__=__mul__
 def __truediv__(u,v):
  if not isinstance(v,Box): v=I(v)
  assert valid(v)
  z=[(a*scale,b) for a in (u.lo,u.hi) for b in (v.lo,v.hi)]
  return Box(min(a//b for a,b in z),max(-((-a)//b) for a,b in z))
 def __lt__(u,v):
  if not isinstance(v,Box): v=I(v)
  return u.hi<v.lo
 def __gt__(u,v):
  if not isinstance(v,Box): v=I(v)
  return u.lo>v.hi
 @property
 def mid(u):
  m=(u.lo+u.hi)//2
  return Box(m,m)
 def __float__(u):return (u.lo+u.hi)/(2*scale)
def I(a):
 a=s.Rational(a)
 n,d=int(a.p)*scale,int(a.q)
 return Box(n//d,-(-n//d))
def valid(x): return x.lo>0 or x.hi<0
X,t=s.symbols('X t')
def D(k): return s.Poly(s.jacobi(k,1,1,2*X-1),X).monic().as_expr()
def pol(f,x): return [I(v) for v in reversed(s.Poly(f,x).all_coeffs())]
def ev(a,x):
 r=I(0)
 for v in reversed(a): r=r*x+v
 return r
def mul(a,b):
 p=[I(0)]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):p[i+j]+=x*y
 return p
def J(a):return [I(0)]+[v/(i+1) for i,v in enumerate(a)]
def der(a):return [i*v for i,v in enumerate(a) if i]
def ref(a):
 p=[I(0)]*len(a)
 for i,v in enumerate(a):
  for j in range(i+1):p[j]+=(-1)**j*int(s.binomial(i,j))*v
 return p
def basis(a,c):
 p=mul([I(0),-a,I(1)],[I(0),-a,I(1)])
 P=[[I(0)]*i+p for i in range(3)]
 V=[c*ev(d6,c)*ev(J(z),a)-a*ev(d6,a)*ev(J(z),c) for z in P]
 k=max((i for i in range(3) if valid(V[i])),key=lambda i:abs(float(V[i].mid)))
 V=[v/V[k] for v in V]
 return [mul(p,[V[k] if k0==i else -V[i] if k0==k else I(0) for k0 in range(3)]) for i in range(3) if i!=k]
def det(a):
 z=I(0)
 for p in permutations(range(len(a))):
  r=I((-1)**sum(p[i]>p[j] for i in range(len(p)) for j in range(i+1,len(p))))
  for i,j in enumerate(p):r*=a[i][j]
  z+=r
 return z
def sign(v):
 return int(v>0)-int(v<0)
def hull(a,b):return Box(a.lo,b.hi)
d6=pol(D(6),X);d5=pol(D(5),X)
def separates(F,K,c):
    R=[I(-1)*c,I(1)]; R2=mul(R,R)
    def row(u,v,w):return [sum(J(mul(mul(x,y),w))) for x in u for y in v]
    base=[row(F,K,[I(1)]),row(F,K,R),row(list(map(J,F)),K,[I(1)])]
    extra=[row(list(map(der,F)),list(map(der,K)),R2),row(F,list(map(der,K)),R2)]
    return any(valid(det(base+[v])) for v in extra)
def check_hulls(total, product, expected=270):
 Q=(X-t)*(X**2-total*t*X+product*t*t)
 rem=[s.rem(v,Q,X) for v in (D(6),D(5),X*D(6))]
 H=s.Matrix([[s.expand(z).coeff(X,i) for z in rem] for i in range(3)])
 f=s.Poly(H.det(method='domain-ge'),t)
 count=0
 for (l,r),mult in f.intervals(eps=s.Rational(1,10**58)):
  assert mult==1
  T=hull(I(l),I(r))
  h=[[ev(pol(H[i,j],t),T) for j in range(3)] for i in range(3)]
  for i,j in combinations(range(3),2):
   a,b,c=h[i]; d,e,g=h[j]; delta=a*e-b*d
   if valid(delta):break
  else: raise AssertionError('singular')
  tau=(c*e-b*g)/delta; k=(a*g-c*d)/delta
  p=[-tau*x-k*(d5[i] if i<len(d5) else 0) for i,x in enumerate(d6)]+[I(0)]
  for i,x in enumerate(d6):p[i+1]+=x
  rough=mp.polyroots([float(x.mid) for x in reversed(p)],maxsteps=500,error=False)
  boxes=[]
  for z in sorted(float(r) for r in rough):
   lo,hi=I(str(z-1e-6)),I(str(z+1e-6))
   lsg=sign(ev(p,lo));rsg=sign(ev(p,hi));assert lsg*rsg==-1
   for _ in range(115):
    m=((lo+hi)/2).mid
    sg=sign(ev(p,m))
    if sg==0:break
    if sg==lsg:lo=m
    else:hi=m
   box=hull(lo,hi)
   assert not boxes or boxes[-1]<box
   boxes.append(box)
  assert len(boxes)==7  # Seven disjoint sign changes exhaust a monic septic.
  indices=[i for i,z in enumerate(boxes) if not (z<T or z>T)];assert len(indices)==1
  for i,j in permutations([i for i in range(7) if i not in indices],2):
   a,b,c=T,1-boxes[i],boxes[j]
   F=basis(a,c); K=list(map(ref,basis(b,1-c)))
   assert separates(F,K,c), (float(T),i,j)
   count+=1
  print(f"scale near {float(T.mid):.10f}: {count} assignments excluded", flush=True)
 assert count==expected


def seventh_repeat_matrix(m):
 # z is the repeated seventh clock; u describes the other two early clocks.
 z,u=s.symbols('z u')
 if m==1:
  Q=(X-z)*(X**2+z*X+u*z**2)
  n,d=15*u,10*u-4
 else:
  Q=(X-z)*(X**2-u*z*X-u*z**2)
  n,d=2*(1+u),3*(1-u)
 polys=(D(6),D(5),X*D(6))
 rem=[s.Poly(s.rem(f,Q,X),X) for f in polys]
 M=s.Matrix([[f.nth(k) for f in rem] for k in range(3)])
 M=M.col_join(s.Matrix([[sum(c*(n*z)**k*d**(7-k)
   for (k,),c in s.Poly(f,X).terms()) for f in polys]]))
 def minor(rows):
  f=M.extract(rows,range(3)).det(method='domain-ge')
  return s.Poly(f,z,u).clear_denoms()[1].primitive()[1]
 return z,u,n,d,[minor([j for j in range(4) if j!=i]) for i in (3,0,1,2)]

def check_seventh_repeat_finiteness(m):
 z,u,_,_,(F,G,*_)=seventh_repeat_matrix(m)
 assert F.degree_list()==(15,5) and G.degree_list()==(15,12)
 assert s.Poly(F.as_expr().subs(z,0),u).degree()==0
 f,g=[s.Poly(H.as_expr().subs(u,2),z,modulus=1009) for H in (F,G)]
 assert f.degree()==g.degree()==15 and f.gcd(g).degree()==0
 print(f"monomial degree {m}: seventh-repeat resultant is not identically zero")

def cmp(a,b): return a[0]<b[0] or a[0]>b[0] or a[1]<b[1] or a[1]>b[1]
def add(a,b): return a[0]+b[0],a[1]+b[1]
def prod(a,b):return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def mpval(x):return mp.mpf(x.lo+x.hi)/(2*scale)
def root_boxes(P,digits=33):
    """Enclose every real root by exhausting all complex roots in disjoint discs."""
    import numpy as np  # Proposes centers only; all checks below use dyadic intervals.
    mp.mp.dps=85
    assert valid(P[-1])
    a=[mpval(x) for x in P]
    q=np.roots([float(x/a[-1]) for x in reversed(a)])
    L=len(a)-1
    assert len(q)==L
    boxes=[]
    rad=s.Rational(1,10**digits)
    r=I(rad)
    for f in q:
        ctr=mp.findroot(lambda x:mp.polyval(a[::-1],x),mp.mpc(f.real,f.imag),maxsteps=100)
        im=s.Rational(str(ctr.imag)) if abs(ctr.imag)>mp.mpf('1e-55') else s.S(0)
        re=s.Rational(str(ctr.real))
        c=I(re),I(im)
        b=[]
        for k in range(L+1):
            v=I(0),I(0)
            for j in range(L,k-1,-1):
                v=add(prod(v,c),(P[j]*int(s.binomial(j,k)),I(0)))
            b.append(v)
        def low(t):return max(0,t.lo,-t.hi)
        def high(t):return max(abs(t.lo),abs(t.hi))
        # Rouche: the linear Taylor term dominates on the disc boundary.
        assert max(map(low,b[1]))*r.lo > scale*sum(map(high,b[0]))+sum((I(rad**k).hi)*sum(map(high,b[k])) for k in range(2,L+1)), (float(ctr.real),float(ctr.imag))
        Z=hull(I(re-rad),I(re+rad)),hull(I(im-rad),I(im+rad))
        assert all(cmp(Z,w) for w,_ in boxes)
        assert im==0 or valid(Z[1])
        boxes.append((Z,im==0))
    return [Z[0] for Z,isreal in boxes if isreal]
def check_seventh_repeat(m):
 z,u,n,d,polys=seventh_repeat_matrix(m)
 # Cancel monomial factors that cannot vanish in the chart before elimination.
 def trim(P):
  ez=min(e[0] for e,_ in P.terms())
  eu=min(e[1] for e,_ in P.terms())
  return P.exquo(s.Poly(z**ez*u**eu,z,u)).as_expr()
 F,*tests=map(trim,polys)
 resultants=[s.Poly(s.resultant(F,E,z),u) for E in tests]
 assert all(not r.is_zero for r in resultants)
 R=resultants[0].gcd(resultants[1]).gcd(resultants[2])
 collision=n*n+n*d+u*d*d if m==1 else n*n-u*n*d-u*d*d
 forbidden=s.Poly(u*n*d*(n-d)*collision,u)
 while (g:=R.gcd(forbidden)).degree()>0:
  R=R.exquo(g)
 R=R.primitive()[1]
 assert R.degree()=={1:90,3:110}[m]
 print(f"monomial degree {m}: isolated shape polynomial degree {R.degree()}",flush=True)
 coef=lambda H:[pol(v,u) for v in reversed(s.Poly(H,z).all_coeffs())]
 dc=coef(F); ec=list(map(coef,tests))
 ns=0; pairs=0; ass=0
 for (a,b),mult in s.Poly(R,u).intervals(eps=s.Rational(1,10**55)):
     U=hull(I(a),I(b))
     if m==1:
         if U>I(s.Rational(1,4)):continue
         new=15*U/(10*U-4)
     else:
         if U>I(-4) and U<I(0):continue
         new=2*(U+1)/(3*(1-U))
     ns+=1
     Zs=root_boxes([ev(v,U) for v in dc])
     eps=[[ev(v,U) for v in cs] for cs in ec]
     k=0
     for Z in Zs:
         if any(valid(ev(ep,Z)) for ep in eps):continue
         T=Z*new
         discr=1-4*U if m==1 else U*(U+4)
         assert discr>I(0)
         S=Box(isqrt(discr.lo*scale),isqrt(discr.hi*scale)+1)
         sm=I(-1) if m==1 else U
         old=[Z*(sm-S)/2,Z*(sm+S)/2]
         clocks=[Z,T]+old
         best=[]
         for x,y in combinations(clocks,2):
             a,b=ev(d6,x),ev(d5,x)
             d,e=ev(d6,y),ev(d5,y)
             delta=a*e-b*d
             if valid(delta):best.append((abs(float(delta.mid)),a,b,d,e,x,y,delta))
         assert best, ('minor',float(U.mid),float(Z.mid))
         _,a,b,d,e,x,y,delta=max(best,key=lambda x:x[0])
         c,g=x*a,y*d
         tau=(c*e-b*g)/delta; kap=(a*g-c*d)/delta
         if any(valid((w-tau)*ev(d6,w)-kap*ev(d5,w)) for w in clocks):continue
         p=[-tau*x-kap*(d5[i] if i<len(d5) else 0) for i,x in enumerate(d6)]+[I(0)]
         for i,x in enumerate(d6):p[i+1]+=x
         roots=root_boxes(p,20)
         if len(roots)!=7:continue
         match=[i for i,y in enumerate(roots) if not (Z>y or Z<y)]
         assert len(match)==1
         for i,j in permutations([i for i in range(7) if i not in match],2):
             assert separates(basis(Z,roots[j]),list(map(ref,basis(1-roots[i],1-roots[j]))),roots[j]), (float(U.mid),float(Z.mid),i,j)
             ass+=1
         k+=1; pairs+=1
     print(ns,float(U.mid),k,pairs,ass,flush=True)
 assert (ns,pairs,ass)=={1:(30,30,900),3:(40,40,1200)}[m]
 print(f'{ass} seventh-repeat assignments excluded (degree {m})',flush=True)

def check_eighth_repeat_gate():
 e,f,g,gamma=s.symbols('e f g gamma')
 p=X*(X-1)
 for m,Q,den,num,expected in (
  (1,X**3+f*X-g,5*f-10*g+2,-5,g**2/6),
  (3,X**3-e*X**2-g,3*e+10*g-2,2,-g**4/3),
 ):
  F=-s.integrate(p*(X**m+gamma*Q),X)
  end=s.expand(F.subs(X,1))
  assert s.expand(60*end-(den*gamma-num)*(1 if m==1 else -1))==0
  rem=[s.Poly(s.rem(v,Q,X),X) for v in (p*X**m,p*X**(m+1),F)]
  M=s.Matrix([[v.nth(i) for v in rem] for i in range(3)])
  assert s.cancel(den*M.det().subs(gamma,num/den)-expected*Q.subs(X,1))==0
 print("eighth-repeat primitive determinant identities verified")

def check_first_origin_five():
    """Close the early complete-pair branch without a Jacobi hull search."""
    u,v,w,l,n=s.symbols('u v w l n')
    p=X*(X-1)
    for m,B,R,k,special in (
        (1,X**2+X+u,(4*(u-1)*X-9*u)/30,-s.Rational(2,15),(-s.Rational(2,5),-s.Rational(4,5))),
        (3,X**2-u*X-u,(5*(1+u)-6*X)/20,s.Rational(3,10),(s.Rational(1,9),s.Rational(1,5))),
    ):
        def model(shape,target):
            b=B.subs(u,shape)
            h=X**m+(v*X+w)*b
            F=-s.integrate(p*h,X)
            sol=s.solve(F.subs(X,1),target)[0]
            Fp=s.cancel(F.subs(target,sol)/p)
            H=h.subs(target,sol)
            rem=s.Poly(s.rem(Fp+X**m*(l+n*X),b,X),X)
            ell=(l+n*X).subs(s.solve(rem.all_coeffs(),[l,n]))
            K=s.cancel((Fp+H*ell)/b)
            P=s.cancel(((v*X+w)*R.subs(u,shape)-k*X*(X-1)).subs(target,sol))
            return K,P
        K,P=model(u,w)
        if m==1:
            den=5*u+4
            first,second=2*den*X-5*(u+1),(10*u-4)*X-15*u
            T0,T1=5*(u+1)/(2*den),15*u/(10*u-4)
            assert s.cancel(P.subs(X,T0)-(5*u+2)**2/(12*den**2))==0
            assert s.cancel(P.subs(X,T1)+u*(5*u+2)*(2*u*v+v-3)/(4*(5*u-2)**2))==0
            assert s.cancel(K.subs({X:1,v:3/(2*u+1)}))==0
            expected=X**2*second**2*first/(21600*den**2)
        else:
            den=5*u-1
            first,second=3*den*X-8*u+2,3*(u-1)*X+2*(u+1)
            T0,T1=(8*u-2)/(3*den),2*(u+1)/(3*(1-u))
            assert s.cancel(P.subs(X,T0)-(9*u-1)**2/(30*den**2))==0
            assert s.cancel(P.subs(X,T1)+(u+1)*(9*u-1)*(u*v+1)/(30*(u-1)**2))==0
            assert s.cancel(K.subs({X:1,v:-1/u}))==0
            expected=-X**2*second**2*first/(10800*den**2)
        assert s.cancel(s.resultant(K,P,v)-expected)==0
        K,_=model(special[1],v)
        square=-(25*X-6*w)**2/150 if m==1 else -(10*X-3*w)**2/30
        assert s.cancel(K-square)==0
        K,P=model(special[0],w)
        rr=s.Poly(s.resultant(K,P,X),v)
        roots=s.polys.polytools.ground_roots(rr)
        assert rr.degree()==sum(roots.values())
        for root in roots:
            poly=s.Poly(K.subs(v,root),X)
            assert poly.degree()<2 or not poly.eval(0)*poly.eval(1)*poly.discriminant()
    print("first-origin-five remaining primitive cases excluded")


def check_origin_six_repeat():
    """Exclude a repeated fifth directly after eliminating its early-clock ratios."""
    u,k=s.symbols('u k')
    B=X**2-u*X+u/2-s.Rational(3,10)
    Q=(X-1)*B
    cols=[s.Poly(s.rem(X**(j+1)/s.Integer(j+1)-k*(1-X)*X**j,Q,X),X)
          for j in (1,2,3)]
    M=s.Matrix([[f.nth(i) for f in cols] for i in range(3)])
    target=-(k-1)*(5*u-3)*(20*k*u-24*k+5*u-3)/2400
    assert s.cancel(M.det()-target)==0
    M=M.subs(k,(3-5*u)/(20*u-24)).col_join(s.Matrix([[s.Rational(1,j) for j in (2,3,4)]]))
    null=s.Matrix([3,-12,10])
    assert all(s.cancel(v)==0 for v in M*null)
    minors=[s.fraction(s.cancel(M.extract(i,j).det()))[0]
            for i in combinations(range(4),2) for j in combinations(range(3),2)]
    assert s.Poly(s.gcd_list(minors),u).degree()==0
    h=X*(10*X**2-12*X+3)
    a,b=[s.Poly(s.rem(f,B,X),X) for f in (s.integrate(X*Q,X),X*(X-1)*h)]
    det=a.nth(0)*b.nth(1)-a.nth(1)*b.nth(0)
    assert s.cancel(100000*det+(5*u-7)*(5*u-6)*(5*u-3)**2*(25*u-23))==0
    # Match the middle split model on the two early split labels.
    v,w=s.symbols('v w')
    B=B.subs(u,s.Rational(23,25))
    M=X*(X-1)
    H=h+B*(v*X+w)
    F=-s.integrate(M*H,X)
    assert s.expand(1500*F.subs(X,1)-v+25)==0
    H,F=(p.subs(v,25) for p in (H,F))
    reduced=s.cancel(F/M)
    ell=s.rem(-reduced*s.invert(h,B,X),B,X)
    assert s.cancel(ell-X-6*w/175)==0
    assert s.cancel((reduced+H*ell)/B-(175*X+6*w)**2/1050)==0
    print("sixth-origin repeated-fifth square excludes two remaining split labels")


if __name__ == '__main__':
 check_eighth_repeat_gate()
 check_first_origin_five()
 check_origin_six_repeat()
 if '--symbolic' not in argv and '--seventh' not in argv:
  print('sixth-origin repeated fifth abscissa',flush=True)
  check_hulls(s.Rational(23,25),s.Rational(4,25),expected=210)
 for m, total, product in ((1,-1,-s.Rational(4,5)),(3,s.Rational(1,5),-s.Rational(1,5))):
  print(f'monomial degree {m}',flush=True)
  if "--symbolic" in argv:
   continue
  if "--seventh" in argv:
   check_seventh_repeat(m)
  else:
   check_hulls(total,product)
   check_seventh_repeat_finiteness(m)
