"""Original-field forcing of H(y) and symmetry of the two unordered actual middle pegs."""
from headsymmetric import hl
import sympy as sy
def bridge():
 H=hl;can=H.can;s,y=H.s,H.y;D,k,T0,T1,A0,A1,ds=H.directfield(True,0);a,b=map(H.expr,ds[5:7]);w=H.divide(k,2*y-3*s+1);Hf=lambda x:can(-(x**3-9*x*x+18*x-6)/8)
 assert all(can(H.term(ds[-1],z)-Hf(z))==0 for z in (s,y))
 for p0,p1 in ((T0,T1),(A0,A1)):H.divide(can(p0+p1*Hf(y)),w)
 U,V=H.divide(T1,s-a),H.divide(A1,s-a);assert U.degrees()[0]==V.degrees()[0]==1
 slope=can(H.cf(U,0,0)*H.cf(V,0,1)-H.cf(V,0,0)*H.cf(U,0,1));w0=H.seval(w);u=H.seval(U);t,x=sy.symbols('s y');F=lambda f:sy.Poly(f,t,extension=sy.sqrt(2));q=F(H.seval(slope));j=F(sy.resultant(w0,u,x));assert q.gcd(j).degree()==0
 S=s+y;P=s*y;G=can(P*(S-a-5)-b*(S-3)*(S-6)+6)
 assert can(32*w-G)==0
 # Since H(y) satisfies the first-three-moment combination of (Z-a)(Z-b),
 # and s!=a,b physically, the actual strict fifth tap to s equals zero.
 M=[y-1-2*Hf(y),y*y/2-y-2*Hf(y),y**3/3-y*y-H.FlQ(4,3)*Hf(y)]
 assert can(M[2]-(a+b)*M[1]+a*b*M[0])==0
 print('exact two fifth readings force h(y)=H(y); slopes have no common zero on the symmetric component',q.degree(),j.degree(), 'ordinary ranks',w.degrees()[:2],flush=True)
 return q,j
if __name__=='__main__':bridge()
