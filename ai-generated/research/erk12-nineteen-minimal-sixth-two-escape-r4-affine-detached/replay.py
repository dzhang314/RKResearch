"""Exact three upper templates for the last detached rank-one two-escape affine chart."""
import sympy as s
from itertools import combinations
X,a,y,t,Z=s.symbols("X a y t Z")
R=s.Rational
H=X**2-(1+y)*X+(1+4*y+y*y)/6
assert all(s.expand(s.integrate(X**j*H,(X,y,1)))==0 for j in (0,1))
assert s.expand(s.integrate((X-y)*H,(X,t,1))-(t-y)**2*(t-1)*(-3*t+2*y+1)/12)==0
H1=(X-t)**2-R(4,5)*(1-t)*(X-t)+R(1,10)*(1-t)**2
assert all(s.expand(s.integrate(X**j*(X-1)*H1,(X,t,1)))==0 for j in (0,1))
u,v=s.symbols("u v")
Duv=50*u*u*v*v-60*u*v*(u+v)*Z+(15*(u+v)**2+45*u*v)*Z*Z-20*(u+v)*Z**3+6*Z**4
L=lambda j:Z**(j+3)/R(j+3)-(u+v)*Z**(j+2)/R(j+2)+u*v*Z**(j+1)/R(j+1)
assert s.expand(L(1)*L(3)-L(2)**2-Z**6*Duv/3600)==0
LL=[s.expand(s.legendre(i,2*X-1)) for i in (5,6,7)]
JJ=[s.expand(s.jacobi(i,0,1,2*X-1)) for i in (4,5,6,7)]
def pr(f):return s.Poly(f,a).clear_denoms()[1].primitive()[1]
def poly(c,p):return s.Poly(sum(v*a**i for i,v in enumerate(c)),a,modulus=p)
specs=[
 (a,(2*a+1)/3,H.subs(y,a),13,[17,18,17,17],(0,1),12,(16,14,68),(9,2,10),(2,8)),
 (a,1,H.subs(y,a),13,[12,13,17,12],(0,2),10,(12,10,52),(12,12,8),(4,5)),
 (1,a,H1.subs(t,a),19,[12,13,12,17],(0,1),8,(12,10,52),(13,4,4),(7,11)),
]
for j,(yy,tt,h,p,rawdeg,pair,rres,degs,leads,values) in enumerate(specs):
 def mat(js):
  rs=[s.Poly(s.rem(f,h,X),X) for f in js]
  return s.Matrix([[f.subs(X,yy) for f in js],[f.subs(X,tt) for f in js],
                   [q.nth(1) for q in rs],[q.nth(0) for q in rs]])
 M=mat(LL)
 ds=[pr(M[list(rows),:].det()) for rows in combinations(range(4),3)]
 assert [d.degree() for d in ds]==rawdeg
 g=s.gcd(s.gcd(ds[0],ds[1]),s.gcd(ds[2],ds[3]))
 assert s.expand(g.monic().as_expr()-(a-1)**2)==0
 As,Bs=[s.Poly(pr(s.cancel(ds[i].as_expr()/(a-1)**2)),a,modulus=p) for i in pair]
 assert (As.degree(),Bs.degree())==tuple(rawdeg[i]-2 for i in pair)
 assert As.resultant(Bs)%p==rres
 M=mat(JJ); det=pr(M.det())
 A=pr(s.cancel(det.as_expr()/(a-1)**5))
 assert A.eval(1)!=0
 cc=[(-1)**i*M[[0,1,2],[j for j in range(4) if j!=i]].det() for i in range(4)]
 K=pr(cc[-1])
 P=sum(c*f for c,f in zip(cc,JJ))
 Q,re=s.div(P,h*(X-yy)*(X-tt),X)
 assert s.degree(Q,X)==3 and all(s.rem(r,A.as_expr(),a)==0 for r in s.Poly(re,X).all_coeffs())
 ph=s.Poly(h,X); uv=ph.nth(0); ss=-ph.nth(1)
 lower=50*uv**2-60*uv*ss*X+(15*ss**2+45*uv)*X**2-20*ss*X**3+6*X**4
 T=pr(s.resultant(Q,lower,X))
 assert (A.degree(),K.degree(),T.degree())==degs
 assert s.gcd(A,K).degree()==s.gcd(A,T).degree()==0
 aa,kk,uu=[s.Poly(q,a,modulus=p) for q in (A,K,T)]
 assert (aa.degree(),kk.degree(),uu.degree())==degs
 assert tuple(f.LC()%p for f in (aa,kk,uu))==leads
 assert (aa.resultant(kk)%p,aa.resultant(uu)%p)==values
 if j==2:
  assert poly([2,14,4,10,5,10,3,0,10,3,14,3],p)*kk.rem(aa)+poly([5,8,0,9,2,9,14,14,3,2],p)*aa==poly([1],p)
  assert poly([10,7,7,17,13,13,17,0,5,12,16,2],p)*uu.rem(aa)+poly([18,5,15,0,6,14,12,12,3,5,8],p)*aa==poly([1],p)
 print("template",j+1,"mod",p,"raw pair resultant",rres,"weighted degrees",degs,"resultants",values)
