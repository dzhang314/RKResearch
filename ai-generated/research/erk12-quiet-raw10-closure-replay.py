"""Exact arithmetic replay for the ERK12 quiet raw10 scoped exclusion (prime 73)."""
from sympy import *
C,R,m,G,z = symbols('C R m G z')
J=lambda z:z*z-(3*z-m)/(2*(2-m))
P=lambda z:(z-G)*J(z)
ell=lambda z:z*(z-1)**2/4
M=lambda z:z*z*(6*z*z-15*z+10)/120
q=lambda z:(z-G)*(z-m)
n=lambda z:-6*z*z+9*z-1+cancel((P(1)-P(z))/((1-z)*P(1)))
dG=R*(C-m)-m*(C-1)
g0=R*C*(1-m)/dG
Sh=factor((n(R)*q(C)+30*(C-1)*M(C)*q(R)/ell(C)).subs(G,g0))
U=cancel(Sh*m*(C-1)*(R-1)*(m-1)*dG/(C*R*(m-C)*(m-R)))
F=6*C**4-27*C**3+45*C*C-30*C+5
N=9*C**3-36*C*C+51*C-25
p0=cancel(U.subs(R,C*N/F)*F**2/(C-1))

a,Y=symbols('a Y')
p=73
D5=lambda x:132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
mark=div(D5(a*C)-C**3*(2*C*C-6*C+5)*D5(a),C-1,C)[0]
def moments(H):
    H=Poly(H,Y)
    M=[sum(27720*Rational(1,(j+k+2)*(j+k+3))*H.nth(k)
           for k in range(H.degree()+1)) for j in range(5)]
    return [expand(M[0]*M[i+1]-M[1]*M[i]) for i in (1,2,3)]
def unit(eqs,*xs):
    assert list(groebner(eqs,*xs,modulus=p,order='grevlex'))==[1]
L=Poly(p0,m).LC()
assert Poly(p0,C,m).degree_list()==(9,2) and Poly(p0,C,m).coeff_monomial(C**9*m**2)==18
assert Poly(p0,C).LC()==18*(m**2+6*m-9) or expand(Poly(p0,C).LC()-18*(m**2+6*m-9))==0
assert Poly(m*m+6*m-9,m,modulus=p).gcd(Poly((3-2*m)*(2-m),m,modulus=p)).degree()==0
H=(Y-a)*((3-2*m)*Y-3*(1-m)*a)*(2*(2-m)*Y*Y-3*a*Y+m*a*a)
unit([m*m+6*m-9,132*a**5-2*D5(a),*moments(H)],a,m)
denInf=C*N+(C-1)*F
assert Poly(L,C,modulus=p).gcd(Poly(C*(C-1)*(C-5)*F*denInf,C,modulus=p)).degree()==0
H=(Y-a)*(Y-a*C)*(denInf*Y-a*C*C*N)*(2*Y*Y-a*a)
D5mark=D5(a*C)-C**3*(2*C*C-6*C+5)*D5(a)
unit([L,D5mark,*moments(H)],a,C)
print('both projective clock boundaries excluded')
for v in range(7):
    d=min(3,6-v)
    g=Matrix(d+1,d+1,lambda i,j:Rational(1,(v+i+j+2)*(v+i+j+3))).det()
    assert numer(g)%p and denom(g)%p
assert p0.subs(C,0)==25*m*m
def initial2(eq,x,y):
    W=Poly(eq,x,y)
    assert all(i+j>=2 for (i,j),_ in W.terms())
    return sum(v*x**i*y**j for (i,j),v in W.terms() if i+j==2)
assert expand(initial2(p0,C,m)-25*(m*m+44*C*m-15*C*C))==0
c,t=symbols('c t')
assert expand(initial2(p0.subs({C:1+c,m:1+t}),c,t)-(2*c*c+2*c*t-t*t))==0
assert expand(mark.subs(C,1)-(a*diff(D5(a),a)-D5(a)))==0

from functools import reduce
B0=18*C**4-63*C**3+69*C*C-10*C-15
B1=12*C**4-45*C**3+57*C*C-20*C-5
T=3*C**3-6*C*C+5
K0=diff(p0,m).subs(m,0)
K1=diff(p0,m).subs(m,1)
assert expand(p0.subs(C,1)+(m-1)**2)==0
assert expand(p0.subs(m,0)+C*C*N*B0)==0
assert expand(p0.subs(m,1)+(C-1)**2*T*B1)==0
assert expand(C*N-F-(C-1)*T)==0
for p in [73]:
  for r,L,k,den0,num0 in [(0,N,K0,K0*C-(C-1)*C*F*B0,K0*C),(1,T,K1,K1-C*F*B1,-C*F*B1)]:
    g=Poly(L,C,modulus=p)
    assert g.gcd(Poly(C*(C-1)*F*(B0 if r==0 else B1),C,modulus=p)).degree()==0
    def red(x):
      return Poly(x,C,modulus=p).rem(g).as_expr()
    H=Poly((Y-a)*(Y-a*C)*(red(den0)*Y-a*red(num0))*(2*(2-r)*Y*Y-3*a*Y+r*a*a),Y)
    M=[sum(27720*Rational(1,(j+k+2)*(j+k+3))*H.nth(k) for k in range(6)) for j in range(5)]
    eqs=[M[0]*M[i+1]-M[1]*M[i] for i in range(1,4)]
    X=groebner([L,mark,*eqs],a,C,modulus=p,order='grevlex')
    assert list(X)==[1]
    print('G double-zero branch excluded',r)
  H=Poly((Y-a)**4*(2*Y-a),Y)
  M=[sum(27720*Rational(1,(j+k+2)*(j+k+3))*H.nth(k) for k in range(6)) for j in range(5)]
  X=reduce(lambda x,y:x.gcd(y),[Poly(j,a,modulus=p) for j in [mark.subs(C,1),*[M[0]*M[i+1]-M[1]*M[i] for i in range(1,4)]]])
  assert X.degree()==0
  print('G double-zero branch excluded (1,1)')

den=C*N*(C-m)-m*(C-1)*F
num=C*C*N*(1-m)
H=(Y-a)*(Y-a*C)*(den*Y-a*num)*(2*(2-m)*Y*Y-3*a*Y+m*a*a)
ph=p0
mid=moments(H)

over=GF(p).poly_ring(C,m)
overC=GF(p).poly_ring(C)
Pm=lambda x:Poly(x,m,domain=overC)
Pa=lambda x:Poly(x,a,domain=over)
P=Pm(ph)
D=Pa(mark)
from sympy.polys.rings import ring
from functools import lru_cache
K,x=ring("C",GF(p))
kv=lambda q:K.from_expr(q)
b0,b1,L=map(kv,[P.nth(0),P.nth(1),P.nth(2)])
zero=K.zero
one=K.one
import struct
def prod(u,v):
 if not u or not v: return zero
 d,e=u.degree(),v.degree()
 if min(d,e)<4: return u*v
 assert min(d,e)<2**32//(p-1)**2
 uu=[0]*(d+1);vv=[0]*(e+1)
 for (i,),v0 in u.items():uu[i]=int(v0)
 for (i,),v0 in v.items():vv[i]=int(v0)
 nu=int.from_bytes(struct.pack('<'+'I'*(d+1),*uu),'little')
 nv=int.from_bytes(struct.pack('<'+'I'*(e+1),*vv),'little')
 z=struct.unpack('<'+'I'*(d+e+1),(nu*nv).to_bytes(4*(d+e+1),'little'))
 return K.from_dict({(i,):x%p for i,x in enumerate(z) if x%p})
def mul(x,y):
 u,v=x; s,t=y; z=prod(v,t)
 return prod(L,prod(u,s))-prod(b0,z),prod(L,prod(u,t)+prod(v,s))-prod(b1,z)
def conv(q):
 f=Pm(q)
 return kv(f.nth(0)),kv(f.nth(1))
S=None
for i,e in enumerate(mid):
 rem=Pa(e).prem(D)
 mont=[(i,Pm(q)) for (i,),q in rem.terms()]
 maxd=max(r.degree() for j,r in mont)
 pairs=[(zero,zero) for _ in range(5)]
 for j,r in mont:
  pp=r.prem(P)
  u,v=map(kv,[pp.nth(0),pp.nth(1)])
  k=L**(max(0,maxd-1)-max(0,r.degree()-1))
  pairs[j]=k*u,k*v
 di=[(kv(D.nth(j)),zero) for j in range(5,-1,-1)]
 A=[[(zero,zero) for _ in range(9)] for _ in range(9)]
 for h in range(4): A[h][h:h+6]=di
 for h in range(5): A[h+4][h:h+5]=pairs[::-1]
 @lru_cache(None)
 def det(h,cols):
  if not cols:return one,zero
  u,v=zero,zero
  for k,j in enumerate(cols):
   if A[h][j]!=(zero,zero):
    q,r=mul(A[h][j],det(h+1,cols[:k]+cols[k+1:]))
    if k%2:u-=q;v-=r
    else:u+=q;v+=r
  return u,v
 u,v=det(0,tuple(range(9)))
 G=Poly((prod(L,prod(u,u))-prod(b1,prod(u,v))+prod(b0,prod(v,v))).as_expr(),C,modulus=p)
 print('norm',i,G.degree(),flush=True)
 S=G if S is None else S.gcd(G)
 print('gcd degree',S.degree(),flush=True)
assert S.degree()==589
print('common norm degree',S.degree())
h=S*Poly((L*kv(D.LC())).as_expr(),C,modulus=p)
for f,_ in factor_list(h)[1]:
 if f.eval(0)==0: continue
 print('check C factor',f.as_expr(),flush=True)
 fs=[Poly(e,C,domain=GF(p).poly_ring(a,m)).rem(Poly(f.as_expr(),C,domain=GF(p).poly_ring(a,m)),auto=False).as_expr() for e in [ph,mark,*mid]]
 B=groebner([f.as_expr(),*fs],a,m,C,modulus=p,order='grevlex')
 print('  unguarded basis size:',len(B.polys))
 nonzero_h=Poly(den,C,domain=GF(p).poly_ring(m)).rem(Poly(f.as_expr(),C,domain=GF(p).poly_ring(m)),auto=False).as_expr()
 nonzero_n=Poly(num,C,domain=GF(p).poly_ring(m)).rem(Poly(f.as_expr(),C,domain=GF(p).poly_ring(m)),auto=False).as_expr()
 if list(B)!=[1]:
  for g in [nonzero_h,nonzero_n]:
   V=symbols('V')
   W=groebner([B0.as_expr() for B0 in B.polys]+[V*a*g-1],V,a,m,C,modulus=p,order='grevlex')
   assert list(W)==[1]
print('all finite special-fiber factors excluded')
