from early import *
import two
import sympy as sp

def m2():
 t=t0;y=[z,o,t];a2=-(t+1)/(6*(2*t-1));g=[z,o/6,t*t*(2-t)/(6*(2*t-1))];assert g[-1]==t/6+a2*t*(t-1)
 K,L=expose([z,o,t],[z,o/6,t/6+a*t*(t-1)]);assert 2*(1+6*a*(t-1))*K(z)==-t*(12*t*a+t-6*a+1)
 S,pp,K,D,E,U,C,(l,c)=two.dp(y,g);P=t*t-4*t+1;J=t*t-3*t+1;H=5*t*t-14*t+5
 Rr=K*c**2+D*c*l+E*l*l
 assert not (200*(2*t-1)*(t-2)**2*Rr + Y**4*(P*Y+t*(t+1))**2).c
 x=-t*(t+1)/P;beta=1/(2*(2*t-1));assert 10*(t-2)*P**2*l(x)==3*t**2*(t+1)**2*J
 assert 4*(t-2)**2*(2*t-1)**2*P**4*(D(x)**2-4*K(x)*E(x))==cv(fmpq(9,4))*J**2*t**4*(t+1)**4
 assert 2*P**2*K(x)==-(2*t-1)*t**2*(t+1)**2
 assert l(x)*beta==c(x) and not K(x)*beta**2+D(x)*beta+E(x)
 gx=pp(x)+beta*S(x);assert 6*P**3*gx==-(t-2)*(t+1)*H*t**2
 y.append(x);g.append(gx);S,pp,K,D,E,U,C,(l,c)=two.dp(y,g);V=c*U-l*C
 assert not (60*(t-2)*(2*t-1)*H*V-P**2*Y**3*(Y-x)**2).c
 print('m=2: mandatory third regular time and slope, including zero linear pivot; fourth regular eliminant is a nonzero multiple of Y³(Y−x3)².')

def stages(t,k,ds):
 aa=ds*(t+k);y=[z,o,t];g=[z,o/6,t/6+aa*t*(t-1)];S,p,K,D,E,U,C=dp(y,g);eq=K*ds**2+D*ds+E;u=-eq[0]/eq[1];gg=p(u)+ds*S(u);y.append(u);g.append(gg)
 return y,g

def smallfac(num,allowed,deg):
 fs=num.factor()[1];out=[]
 for f,m in fs:
  if f.degrees()==deg:out.append(f)
  else:assert any(not (R(f)/R(h)).n.total_degree() and not (R(f)/R(h)).b.total_degree() for h in allowed),f
 assert len(out)==1;return out[0]

def same(A,B):
 u=R(A)/R(B);return not u.n.total_degree() and not u.b.total_degree()

def m34():
 t,k,ds=t0,a,d;aa=ds*(t+k)
 F=-24*aa**2+24*aa*ds*t-12*aa*ds-2*aa*t+10*aa+2*ds*t*t-2*ds*t+2*ds-1
 A=1-6*ds*k;B=12*t*k*ds+6*t*ds-3*t+12*k*k*ds+6*k*ds-2*k-1
 W4=4*k*k*ds+10*k*ds+4*ds-3;kap=k-1;P=ds*(k*k+4*k+1)-1
 h=48*k**3*ds**2+144*k**2*ds**2-6*k**2*ds+108*k*ds**2-72*k*ds-k+24*ds**2-30*ds+10
 y,g=stages(t,k,ds);assert 3*F*y[3]==-A*B # F is the source formula, B=−(old B0)/d.
 K,L=expose(y,g);p=smallfac(K(z).n,[t.n,B.n],(2,4,3));q=smallfac(L[1](z).n,[ds.n,t.n,B.n],(2,4,3))
 assert same(p.resultant(q,0),W4.n*ds.n**2*kap.n**2*h.n**2*A.n**4)
 ts,ks,dsym=sp.symbols('t k d');loc={'t':ts,'a':ks,'d':dsym};pol=lambda h:sp.sympify(str(h).replace('^','**'),locals=loc)
 sF=pol(F.n);sH=pol(h.n);c1=[]
 for poly in map(pol,(p,q)):
  cc=sp.Poly(poly,ts);c1.append(cc.nth(1));assert sp.rem(cc.nth(2),sH,dsym)==0
  assert sp.rem(sp.expand(cc.nth(1)*sF-(cc.nth(0)+cc.nth(1)*ts)*sp.diff(sF,ts)),sH,dsym)==0
 G=sp.groebner([sH]+c1,dsym,ks,domain=sp.QQ);assert G.reduce(sp.expand((dsym*(ks-1))**6))[1]==0
 yz,gz=stages(t,o,ds);Kz,Lz=expose(yz,gz);assert  Kz(z)*((6*t*ds+6*ds-1)*(6*t*t*ds-6*ds+1))==-9*ds*(6*ds-1)*t**2*(t+1)**2
 assert yz[3]*(6*t*ds+6*ds-1)==-(6*ds-1)*(t+1)
 print('m=3: on nonmonomial chart, two required zero entries force k=1 or conic H=0. Conic endpoint equations force [d(k−1)]^6=0. At k=1 a vanishing entry forces u=0.')
 x=-A*(1-k)/(6*P);S,p0,K0,D,E,U,C=dp(y,g);beta=C[0](x)/U[0](x);num=beta.n
 assert same(num,(ds*P*F).n) # if beta denominator vanished on exceptional W6, the quadratic has nonzero leading coefficient.
 assert not K0(x)*beta**2+D(x)*beta+E(x)
 gx=p0(x)+beta*S(x);y=y+[x];g=g+[gx];K,L=expose(y,g)
 guard=[kap.n,A.n,t.n,B.n,ds.n];p=smallfac(K(z).n,guard,(2,6,4));q=smallfac(L[1](z).n,guard,(2,4,3));r=smallfac(L[2](z).n,guard,(4,10,7))
 rr=p.resultant(q,0);H=smallfac(rr,[W4.n,ds.n,kap.n,A.n],(0,5,3));r2=q.resultant(r,0);other=[]
 for f,m in r2.factor()[1]:
  if not any(same(f,h) for h in [W4.n,ds.n,kap.n,A.n]):other.append(f)
 assert sorted(f.degrees() for f in other)==[(0,2,1),(0,2,1),(0,3,2)]
 ex=pol((kap*P).n)
 for v in other:
  G=sp.groebner([pol(H),pol(v)],dsym,ks,domain=sp.QQ);assert G.reduce(sp.expand(ex**3))[1]==0
 print('m=4: signed K,L1,L2 eliminants imply two small simultaneous parameter polynomials; every possible ideal contains [(k−1)(d(k²+4k+1)−1)]³. Both factors are forbidden for the distinct fourth clock, including the exceptional slope case.')

def gram():
 from math import factorial as f
 for j in (2,3,4):
  a=sp.Matrix(3,3,lambda i,k:sp.Rational(f(i+k+1)*f(j),f(i+k+j+2)));assert a.det()>0
 print('Monomial restart: all three rational 3×3 Jacobi Grams for X(1−X)^j, j=2,3,4, are nonsingular.')
if __name__=='__main__':m2();m34();gram()
