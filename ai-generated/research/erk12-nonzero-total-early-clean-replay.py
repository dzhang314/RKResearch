"""ERK12 nonzero-total U0: exact finite-free early-read tests."""
from itertools import permutations
from math import prod
import sympy as s

Z=s.symbols('Z')
def probe(p):
 inv=lambda z:pow(int(z)%p,-1,p)
 pol=lambda z:s.Poly(z,Z,modulus=p)
 mod=lambda z:int(z)%p
 rs=[y for y in range(p) if (-1+20*y-120*y*y+300*y**3-330*y**4+132*y**5)%p==0]
 assert s.isprime(p) and len(rs)==5 and 0 not in rs and 1 not in rs
 assert all((20-240*y+900*y*y-1320*y**3+660*y**4)%p for y in rs)
 def det(A):
  A=[list(r) for r in A]; d=1
  for j in range(len(A)):
   pos=next((i for i in range(j,len(A)) if A[i][j]%p),None)
   if pos is None:return 0
   if pos!=j:A[j],A[pos]=A[pos],A[j];d=-d
   u=A[j][j];d=d*u%p;iv=inv(u)
   for i in range(j+1,len(A)):
    m=A[i][j]*iv%p
    A[i]=[(a-m*b)%p for a,b in zip(A[i],A[j])]
  return d%p
 def norm(coef,rr):
  # Inner q1 cubic, outer q2 monic divided quadratic.
  h0,h1,h2=coef[:3]
  def ia(a,b):return tuple((i+j)%p for i,j in zip(a,b))
  def ng(a):return tuple(-i%p for i in a)
  def im(a,b):
   c=[0]*5
   for i,x in enumerate(a):
    for j,y in enumerate(b):c[i+j]=(c[i+j]+x*y)%p
   for k in (4,3):
    for i,h in enumerate([h0,h1,h2]):c[k-3+i]=(c[k-3+i]-c[k]*h)%p
   return tuple(c[:3])
  Z0=(0,0,0)
  def lift(a):return ((int(a)%p,0,0),Z0)
  def neg(a):return (ng(a[0]),ng(a[1]))
  def add(a,b):return (ia(a[0],b[0]),ia(a[1],b[1]))
  def sub(a,b):return add(a,neg(b))
  def mul(a,b):
   t=im(a[1],b[1])
   return (ia(im(a[0],b[0]),ng(im(t,(h1,h2,1)))),
           ia(ia(im(a[0],b[1]),im(a[1],b[0])),ng(im(t,(h2,1,0)))))
  def scale(a,k):return mul(a,lift(k))
  def pw(a,n):
   z=lift(1)
   for _ in range(n):z=mul(z,a)
   return z
  def gm(a,*others):
   for b in others:a=mul(a,b)
   return a
  def ad(a,*others):
   for b in others:a=add(a,b)
   return a
  q1=((0,1,0),Z0);q2=(Z0,(1,0,0));q3=sub(sub(lift(-h2),q1),q2)
  def G(q):
   return gm(scale(q,132),*(sub(q,lift(1-r)) for r in rr))
  g1,g2,g3=map(G,(q1,q2,q3))
  # Three homogeneous rows on the coefficients of the actual quadratic.
  opt=[]
  top12=sub(q1,q2);top13=sub(q1,q3);top23=sub(q2,q3)
  ws=[gm(top23,g2,g3),neg(gm(top13,g1,g3)),gm(top12,g1,g2)]
  for j in (0,1,2):
   one=scale(pw(q1,j),inv(j+2))
   def F2(q):return sub(scale(pw(q,j+3),inv(j+3)),gm(scale(pw(q,j+2),inv(j+2)),q1))
   two=sub(mul(g2,F2(q1)),mul(g1,F2(q2)))
   def F3(q):
    return ad(scale(pw(q,j+4),inv(j+4)),
                neg(gm(scale(pw(q,j+3),inv(j+3)),add(q1,q2))),
                gm(scale(pw(q,j+2),inv(j+2)),q1,q2))
   three=ad(lift(0),*(mul(w,F3(q)) for w,q in zip(ws,[q1,q2,q3])))
   opt.append([one,two,three])
  z=lift(0)
  for cc in permutations(range(3)):
   v=gm(*(opt[j][cc[j]] for j in range(3)))
   z=add(z,neg(v) if sum(cc[j]>cc[k] for j in range(3) for k in range(j+1,3))%2 else v)
  cols=[]
  for t in range(2):
   for k in range(3):
    e=tuple(int(i==k) for i in range(3))
    cols.append(sum(mul(z,(e,Z0) if t==0 else (Z0,e)),()))
  return det(list(zip(*cols)))

 out=[]; bad=[]
 for a,c,d,u,t in permutations(rs):
  if c>d or u>t:continue
  try:
   den=(a-u)*(a-t)+u*t
   e=mod(a*u*t*inv(den))
   Q4=pol(prod(Z-r for r in (c,d,u,t)))
   K=mod((2*a-1-e)*inv(1-a))
   Pe=mod(e*(e-a)*K)
   LP=mod(1-e*(c+d-a)*inv(c*d))
   num=mod(-Pe*e*(e-a))
   lead=mod(Pe*LP-a*e*Q4.eval(e)*inv(c*d*u*t))
   PP=mod(num*inv(lead));SS=mod(a+(c+d-a)*PP*inv(c*d))
   Q2=pol(Z**2-SS*Z+PP)
   R=pol(Z-e)*(-4*Q4-pol(1-Z)*Q4.diff())
   l0,l1=[Q4.rem(Q2).nth(i) for i in (0,1)]
   r0,r1=[R.rem(Q2).nth(i) for i in (0,1)]
   d0,d1=[(pol(-Z)*Q4).rem(Q2).nth(i) for i in (0,1)]
   piv=mod(l0*r1-l1*r0)
   b0=mod((d0*r1-d1*r0)*inv(piv))
   k=mod((l0*d1-l1*d0)*inv(piv))
   Q3=((pol(Z+b0)*Q4+k*R).exquo(Q2))
   H3=pol(-Q3.as_expr().subs(Z,1-Z))
   assert H3.degree()==3 and H3.LC()==1
   n=norm([H3.nth(i) for i in range(4)],(c,d,u,t))
   out.append((den,lead,piv,n))
   if not n:bad.append((a,c,d,u,t,'norm',list(H3.all_coeffs())))
  except ValueError:
   bad.append((a,c,d,u,t,'den',locals().get('e'),locals().get('lead'),locals().get('piv')))
 return rs,len(out),[prod(col)%p for col in zip(*out)],bad,norm


p=283
roots,count,products,bad,norm=probe(p)
assert roots==[69,106,142,178,215] and count==30 and not bad
assert products==[273,260,171,246]
print(p,roots,count,products)

# When stage 13 or 14 instead carries the outside root, reuse exactly the same norm.
inv = lambda y: pow(int(y) % p, -1, p)
pol = lambda y: s.Poly(y, Z, modulus=p)
mod = lambda y: int(y) % p
proper_pair = prod(2*a-d-1 for a, d in permutations(roots, 2)) % p
assert proper_pair == 18

count, products = 0, [1, 1, 1, 1]
for a, c, d, u, t in permutations(roots):
    if u > t:
        continue
    f = (a-c)*(a-u)*(a-t)
    cut = c*u*t
    den = d*f+(a-d)*cut
    z = mod(a*(a-d)*cut*inv(den))
    rho = lambda y: mod((1-d)*inv(1-a)-d*inv(y)+(a-d)*inv(y-a))
    Lc, Lu = mod((c-z)*rho(c)), mod((u-z)*rho(u))
    Ld = mod(Lc+(d-c)*(Lu-Lc)*inv(u-c))
    Pi = pol(prod(Z-r for r in (c, d, u, t)))
    R = pol(Z-d)*(-4*Pi-pol(1-Z)*Pi.diff())
    l0, l1 = Pi.eval(z), R.eval(z)
    r0, r1 = Ld, mod((1-d)*((d-z)*rho(d)-Ld))
    v0, v1 = mod(-z*l0), mod(-d*Ld)
    pivot = mod(l0*r1-l1*r0)
    b = mod((v0*r1-v1*l1)*inv(pivot))
    k = mod((l0*v1-r0*v0)*inv(pivot))
    Q3 = (pol(Z+b)*Pi+k*R).exquo(pol((Z-d)*(Z-z)))
    H3 = pol(-Q3.as_expr().subs(Z, 1-Z))
    assert H3.degree() == 3 and H3.LC() == 1
    nrm = norm([H3.nth(i) for i in range(4)], (c, d, u, t))
    assert nrm
    for i, value in enumerate((2*a-d-1, den, pivot, nrm)):
        products[i] = mod(products[i]*value)
    count += 1

assert (count, products) == (60, [172, 29, 58, 32])
print(p, proper_pair, count, products)
