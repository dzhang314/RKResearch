"""Independent physical-coordinate interpolation at 1783; no symbolic chart imports."""
from flint import nmod_poly
from functools import lru_cache
from itertools import combinations
from hashlib import sha256
p,t,u,g=1783,79,191,1650
iv=lambda v:pow(int(v)%p,-1,p)
P=lambda x:nmod_poly([int(i)%p for i in x],p)
Z=P([0,1]);L4=P([iv(70),-2*iv(7),9*iv(7),-2,1]);L3=P([-iv(20),3*iv(5),-3*iv(2),1])
A,B=(2+2*t)%p,(3+4*t)%p;m=(1+6*t)*iv(2)%p
ha,hb=(A-1)*iv(2)%p,(B-1-m)*iv(2)%p;k=(1+2*u-u*u)%p
def prod(xs):
 v=1
 for q in xs:v=v*q%p
 return v
def van(xs):return prod(xs[j]-xs[i] for i,j in combinations(range(len(xs)),2))
@lru_cache(None)
def basis(xs):
 ret=[]
 for i in range(len(xs)):
  f=P([1])
  for j,x in enumerate(xs):
   if i!=j:f*=Z-x
  ret.append(f*iv(f(xs[i])))
 return ret
def interp(xs,ys):return sum((f*y for f,y in zip(basis(tuple(xs)),ys)),P([]))
def six():
 # Solve the four-tap normalized forward moments symbolically in the clock.
 H=(P([A*B,-A-B-A*B,1+(A+B)*iv(2),-iv(3)])*iv(-4*iv(3)+2*(A+B)-2*A*B))
 assert int(H(A))==ha and int(H(B))==hb
 return H
def det(a,b,c):return sum((a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3]) for i in range(3)),P([]))
hilbert=[[16,-120,240,-140],[-120,1200,-2700,1680],[240,-2700,6480,-4200],[-140,1680,-4200,2800]]
assert all(sum(hilbert[i][k]*iv(k+j+1) for k in range(4))%p==int(i==j) for i in range(4) for j in range(4))
mexp=[[(1,1),(2,1),(9,1),(10,1),(11,1)],[(1,3),(2,3),(7,1),(9,1),(10,1),(11,1),(14,1)],[(1,3),(2,3),(7,1),(9,2),(10,2),(11,2),(12,1),(14,1),(16,1)],[(1,2),(2,2),(9,2),(10,2),(11,2),(14,1),(15,1)]]
rexp=[[(1,4),(2,4),(7,1),(8,2),(12,1),(14,2),(16,3)],[(1,2),(2,2),(7,1),(12,1),(14,2),(15,1),(16,1)]]
def point(s):
 y=(6+4*t-s)%p;a,b,q,q5=(g*i%p for i in (A,B,s,y));c,x=(1-g*(1+u))%p,(1-g)%p;H=six()
 hv,hh=int(H(s)),int(H(y))
 if len(set((a,b,q,q5,c,x)))!=6 or not hv*hh:return
 heads=(a,b,q);hs=(ha,hb,hv);sites=(*heads,q5);ys=(A,B,s,y)
 E=interp((A,B),(int(L4(a))*iv(ha),int(L4(b))*iv(hb)))
 D=(int(L4(q))-int(E(s))*hv)*iv((s-A)*(s-B))%p
 us=(g,s-A,s-B,x-a,x-b,c-a,c-b,x-q,c-q,y-A,y-B,y-s,x-q5,c-q5,hv,hh,D)
 if not all(v%p for v in us):return
 def div(f,ex):return f*iv(prod(pow(us[i],n,p) for i,n in ex))
 d=g*g*(B-A)*(s-A)*(s-B)*hv%p;omega=g**3*van(ys)*hv*hv*hh*hh%p
 five=(*heads,c,x);four=(*heads,x);cz=[van(five)*iv(prod(e-f for f in five if f!=e))*int(L4(e))%p for e in five]
 M=[[] for _ in range(7)]
 for S in (Z*L4,-L4,L3):
  F=interp(heads,[d*int(S(e))*iv(h) for e,h in zip(heads,hs)])
  M[0].append(P([int(F(x)),-int(S(x))]));M[1].append(P([k*int(F(c)),-2*int(S(c))]))
  M[2].append(P([sum(k*k*cz[i]*(d*iv(h))**2*int(S(e)) for i,(e,h) in enumerate(zip(heads,hs))),2*k*cz[3]*int(F(c))+k*k*cz[4]*int(F(x))]))
  M[4].append(P([hh*int(F(q5))-d*int(S(q5))]))
  def signed(z):
   R=interp(four,[-(d*iv(h))**2*int(S(e))*int(L4(e)) for e,h in zip(heads,hs)]+[-z*int(F(x))*int(L4(x))])
   return van(four)*(d*int(F(q5))*int(L4(q5))+hh*int(R(q5)))%p
  W=interp((0,1),(signed(0),signed(1)));assert int(W(2))==signed(2);M[5].append(W)
  moments=[sum(pow(e,j,p)*int(S(e))*iv(h*h*prod(e-v for v in sites if v!=e)) for e,h in zip(sites,(*hs,hh)))%p for j in range(4)]
  V=P([sum(r[j]*moments[j] for j in range(4)) for r in hilbert])
  M[6].append(P([omega*(int(L4(x))*int(V(c))-int(L4(c))*int(V(x)))]))
 tags=((0,1,4),(0,2,4),(0,4,5),(0,4,6))
 ma=[div(det(*(M[i] for i in tag)),ex) for tag,ex in zip(tags,mexp)]
 if [f.degree() for f in ma]!=[2,2,2,1]:return
 return [int(div(int(ma[2*i].resultant(ma[2*i+1])),rexp[i]))%p for i in (0,1)]
def run():
 xs=[];pairs=[]
 for s in range(p):
  a=point(s)
  if a is not None:xs.append(s);pairs.append(a)
  if len(xs)==35:break
 ab=[interp(xs[:13],[a[i] for a in pairs[:13]]) for i in (0,1)]
 assert all([int(f(s)) for f in ab]==a for s,a in zip(xs,pairs))
 d,h,l=ab[0].xgcd(ab[1]);assert d==1 and ab[0]*h+ab[1]*l==1
 seq=[[int(i) for i in f.coeffs()] for f in (*ab,h,l)]
 dig=sha256((';'.join(','.join(map(str,z)) for z in seq)).encode()).hexdigest()
 print('p=1783 t=79 u=191 g=1650: 35 direct clock samples; Hilbert monic linear solve, degree-(12,12), leading coefficients',*(f.leading_coefficient() for f in ab))
 print('direct Bezout',dig)
 assert dig=='718760a3f513d22ffbbaa92471630d613d0cdf5c6615463843986deb97e8f9cc'
if __name__=='__main__':run()
