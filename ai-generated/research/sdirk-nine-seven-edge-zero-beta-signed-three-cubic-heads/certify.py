"""Characteristic-zero original kernel identity, undivided weighted eliminant, irreducible norm."""
from functools import lru_cache
from math import factorial,comb
from pathlib import Path
import sympy as S
import json,sys
h,t,z,q=S.symbols('h t z q');DC=[9088,33280,-890624,87808,10756480,-23126432,18823840,-6588344,823543]
D=sum(d*q**i for i,d in enumerate(DC));T=7*q+2;c=3*q;a=4*q
lag=lambda j:sum(S.Rational((-1)**(j-i)*comb(j,i),factorial(i))*(1+h)**i for i in range(j+1)).expand()
L3,L4=lag(3),lag(4);G=h*h-2*h-1
@lru_cache(None)
def mu(j,n):
 return sum((S.Rational(comb(n,b)*comb(j,k)*(-1)**(n-b+j-k)*factorial(k),factorial(b+k+1))*T**(b+k)for b in range(n+1)for k in range(j+1)),S.S.Zero)
def fun(F,n):return sum(v*mu(m[0],n)for m,v in S.Poly(F,h).terms()).expand()
def calc():
 # N omits the diagonal in the physical matrix and is J-I in the formal model; words are read from seed to output.
 @lru_cache(None)
 def word(w):
  if not w:return S.S.One
  v=word(w[:-1])
  if w[-1]=='H':return (h*v).expand()
  f=S.integrate(v,h);return (f-f.subs(h,-1)-v).expand()
 A={'NNN':-4,'NNNN':-8,'NNNNN':-5,'NNNNH':1}
 B={'NNN':-14,'NNNN':-26,'NNNH':-2,'NNNNN':-16,'NNNHH':-1,'NNHHN':3}
 assert all(S.expand(sum(v*word(w)for w,v in W.items()))==0 for W in (A,B))
 vb=(2*h*(t+z)-3*t*z-2*h-h*h-14);at=vb.subs(h,3*t/2)
 assert S.factor(4*(vb-at) -(3*t-2*h)*(2*h-t-4*z+4))==0
 # Signed-rank-three requires dependence of these two actual height-three readings.
 u0=G*(h-t)*(h-z);v=[L3,L3*h,L3*h*h,L4,L4*h]
 rs=[S.rem(f,G,h)for f in v]
 M=S.Matrix([[f.coeff(h,i)for f in rs]for i in (0,1)]+[[f.subs(h,y)for f in v]for y in (t,z)])
 raw=[S.factor((-1)**i*M[:,[j for j in range(5)if j!=i]].det(method='domain-ge'))for i in range(5)]
 common=(z-t)*(t*t-2*t-1)*(z*z-2*z-1);J=[S.cancel(i/common)for i in raw];assert all(S.denom(f).is_Integer for f in J)
 J2=sum(J[i]*h**i for i in range(3));J1=J[3]+h*J[4]
 Q,R=S.div((L3*J2+L4*J1).expand(),u0.expand(),h);assert R==0 and S.degree(Q,h)==1
 U=u0.subs(t,2*q);Q=Q.subs(t,2*q);J2=J2.subs(t,2*q);x=q+2*z-2
 lam=mu(0,7);m4=fun(U,4);m3=fun(U*(h-a),3);nu=lambda a,b:fun(L3*(h-a)*(h-b),3)
 L=((c-x)*lam*m3-m4*nu(x,a)).expand()
 NN=(m4*Q.subs(h,c)+lam*(J2.subs(h,x)-J2.subs(h,c))).expand()
 P=S.rem((Q.subs(h,x)*L+nu(c,a)*NN).expand(),D,q);assert S.degree(P,z)==4
 C,R=S.div(P,z-q-1,z);assert S.rem(R,D,q)==0
 C=S.rem(C,D,q);assert S.degree(C,z)==3 and S.degree(S.gcd(S.LC(S.Poly(C,z)),D),q)==0
 # A unique integral primitive representative, in ascending z powers.
 Cpoly=S.Poly(C,z,q).clear_denoms()[1].primitive()[1];C=Cpoly.as_expr()
 if S.Poly(C,z,q).LC()<0:C=-C
 norm=S.Poly(S.resultant(D,C,q),z).primitive()[1]
 if norm.LC()<0:norm=-norm
 assert norm.degree()==24 and norm.is_irreducible and norm.count_roots(-S.oo,S.oo)==16
 boxes=norm.intervals(eps=S.Rational(1,2**24));assert len(boxes)==16 and all(m==1 for b,m in boxes)
 data={'D':DC,'cubic':[[int(v)for v in S.Poly(S.Poly(C,z).nth(i),q).all_coeffs()[::-1]]for i in range(4)],'norm':[int(v)for v in norm.all_coeffs()[::-1]],'real_boxes':[[str(a),str(b)]for (a,b),m in boxes]}
 out=json.dumps(data,sort_keys=True,indent=2)+'\n';dest=Path(__file__).with_name('candidate-data.json')
 if '--emit' in sys.argv:dest.write_text(out)
 else:assert out==dest.read_text()
 print('both three-hop two-mark words exactly pure; true distinctly marked minor produces x=q+2z-2')
 print('original L3 J2+L4 J1=U Q polynomial identity; affine Q; only common wedge content (z−t)G(t)G(z)')
 print('full undivided physical projection z degree four; known x=c factor z−q−1 exactly divides; residual degree three and leading coefficient coprime to diagonal')
 print('absolute norm primitive degree',norm.degree(),'irreducible; exact real roots',len(boxes),'all isolated by disjoint rational boxes')
 return data
if __name__=='__main__':calc()
