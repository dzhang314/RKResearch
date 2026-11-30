from parents import *
def resultnorm(F,Y,S,q):
 n=S.degree();x=Y.gen();cs=[];v=q%S
 for j in range(n):cs.append([v[i] for i in range(n)]);v=(x*v)%S
 return L.det(F,[[cs[j][i] for j in range(n)] for i in range(n)])
def seals(F,Y,p,v,fr,re,g,pe,k,control=None):
 ef,o0,F0,F1,P=six(fr);z,Z=pe[:2];xx=Y.gen();o=F(0);one=F(1);ys=Y.zero();src=lambda f,s,y:ev(rm(f,p,v),(g,z,s,y),0*s+0*y,p);S=src(P,xx,ys);assert S.degree()==7;lead=S[7];S=S/lead;R=lambda a:a%S
 def inv(a):
  h,u,w=a.xgcd(S);assert h==1;return R(u)
 f0,f1=src(F0,xx,ys),src(F1,xx,ys);rho=R(-f0*inv(f1))
 def coef(q,j):return src(cz(q,5,j),xx,ys)
 rows=[[R(coef(A,j)+rho*coef(E,j)) for j in (0,1)] for A,E in ((ef[2],ef[0]),(ef[3],ef[1]))];a0,a1=rows[0];b0,b1=rows[1];h,u,vv=a1.xgcd(b1);u,vv=R(u*inv(h)),R(vv*inv(h));assert R(u*a1+vv*b1)==1;y=R(-u*a0-vv*b0);r1,r2=R(a0+a1*y),R(b0+b1*y);ys0=[src(q,xx,ys) for q in o0[:9]];a,b,m,ha,hb,hs,piv,ra,rt=ys0;hs=R(hs);h5=R(src(o0[5],y,ys)+(y-a)*(y-b)*(y-xx)*rho);ns=[a,b,xx,y];hslist=[ha,hb,hs,h5]
 Om=L.prod(Y.one(),[xx-c for c in pe]);card=[L.prod(Y.one(),[(xx-f)/(e-f) for f in pe if e!=f]) for e in pe];bs=[sum((j/(g**i*(i+1)) for i,j in enumerate(q.coeffs())),o) for q in card];assert all(not b.is_zero() for b in bs)
 def fit(f,t):
  r=ys
  for c in reversed(f.coeffs()):r=R(r*t+c)
  return r
 def delta(pol):
  M=[[h,R(h*t),R(h*t*t),fit(pol,t)] for h,t in zip(hslist,ns)];out=ys
  for per in itertools.permutations(range(4)):
   z=Y.one()
   for i,j in enumerate(per):z=R(z*M[i][j])
   out+=(-1)**sum(per[i]>per[j] for i,j in itertools.combinations(range(4),2))*z
  return R(out)
 D=delta(Om);T=delta(bs[4]*card[3]-k*bs[3]*card[4]);assert S.gcd(S.derivative())==1 and r1.is_zero() and r2.is_zero() and S.gcd(D)==1 and S.gcd(T)==1
 if control is not None:control(F,Y,p,v,fr,re,g,pe,k,S,lead,rho,y,ns,hslist,D,T)
 # Unit determinants of multiplication test all seventh-degree roots without selecting a factor.
 unit=lead*g*k*L.prod(one,[a-b for a,b in itertools.combinations(pe,2)])*L.prod(one,bs)
 for t in (f1,h,D,T):unit*=resultnorm(F,Y,S,t)
 assert not unit.is_zero();return unit
