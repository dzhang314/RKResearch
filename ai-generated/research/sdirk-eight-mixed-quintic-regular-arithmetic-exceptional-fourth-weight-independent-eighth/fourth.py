from base import *
class Actual(Base):
 def W(self,q):
  a=zero
  for j in range(1,q.degrees()[6]+1):a=self.rd(a+co(q,6,j)*sum((U**i*X**(j-i-1)/(i+1) for i in range(j)),zero))
  return a
 def rr(self,f,g):
  a,b,c=[co(f,4,j) for j in (2,1,0)];d,e,h=[co(g,4,j) for j in (2,1,0)];rd=self.rd;return rd(rd(a*h-c*d)**2-rd(a*e-b*d)*rd(b*h-c*e))
 @lru_cache(None)
 def all(self):
  H,D0,Y0,h0,_=self.form();rd,at=self.rd,self.at;A=rd(2+2*v);B=rd(3+4*v);E=rd((X-A)*(X-B));QQ=rd((X-s)*(X-y));N4=rd(E*QQ);t=U-1;c=t-u;k=1+2*u-u*u;L=X**4-2*U*X**3+Q(9,7)*U**2*X**2-Q(2,7)*U**3*X+U**4/70;C=X**3-Q(3,2)*U*X**2+Q(3,5)*U**2*X-U**3/20;ha,hb,hs,hy=[at(H,j) for j in (A,B,s,y)];li=lambda V:rd(((B-X)*rd(at(V,A)*self.inv(ha))+(X-A)*rd(at(V,B)*self.inv(hb)))*self.inv(rd(B-A)));l,lC=li(L),li(C)
  D=self.qu(rd(L-H*l),E);W=self.qu(rd(C-H*lC),E);d,Dy,ws,wy=at(D,s),at(D,y),at(W,s),at(W,y);nz=rd(Dy*r+wy);A0=rd((y-X)*(hs*nz-hy*ws)+(X-s)*d*hy*r);th=rd((y-s)*d*hy);S=rd(A0*L+th*C);T=rd(A0*l+th*lC+(y-s)*d*nz*E);assert not self.mod(rd(S-H*T),N4);jr=rd((y-s)*hs*hy);J=rd(jr*T*l+E*((y-X)*d*at(T,s)*hy+(X-s)*Dy*at(T,y)*hs));N=self.qu(rd(jr*T*T*L-S*J),N4);G=rd(2*at(S,c)*at(T,t)-k*at(S,t)*at(T,c));fs=[G,at(N,t),at(N,c)];print('original cofactor sources',self.j,[(q.degrees()[3],q.degrees()[4],q.degrees()[5]) for q in fs],flush=True)
  N6=rd(N4*(X-c)*(X-t));cols=[self.W(rd(N6*X**j)) for j in (2,1,0)];fc=[rd(H*w) for w in cols]+[-co(T,4,j) for j in (0,1)];rows=[[co(self.mod(q,a),6,i) for q in fc] for a in (E,QQ) for i in (0,1)];mm=[rd((-1)**i*self.det([r[:i]+r[i+1:] for r in rows])) for i in range(5)];conv=lambda q:rd(mm[3]*co(q,4,0)+mm[4]*co(q,4,1));ST,TT=conv(S),conv(T);mass=rd(2*at(ST,c)*at(TT,t)-k*at(ST,t)*at(TT,c));ratio=self.rr(fs[0],fs[2]);out=[]
  for i,q in enumerate((mass,ratio)):
   orig=q
   for w,n,k0 in ((s-y,4,5),(hy,2,5),(d,2,3)):
    for _ in range(n):q=self.qu(q,w,k0)
   assert self.rd(q*(s-y)**4*hy**2*d**2)==orig;h=self.hs(q,Y0,D0);print('original, paid (U,y), and calibrated U degree',self.j,i,[(z.degrees()[3],z.degrees()[5]) for z in (orig,q)],h.degrees()[3],flush=True);out.append(h)
  assert [z.degrees()[3] for z in out]==[100,157];return out
 def hs(self,z,N,D):
  n=z.degrees()[5];p=co(z,5,n);dp=one
  for j in range(n-1,-1,-1):dp=self.rd(dp*D);p=self.rd(p*N+co(z,5,j)*dp)
  return p
def sv(q,mod,v,u,s,idx):
 data={}
 for (j,k,l,n,r,y,x),v0 in q.to_dict().items():
  assert not(r or y or x);data[n]=(data.get(n,0)+int(v0.p)*pow(int(v0.q),-1,mod)*pow(s,j,mod)*pow(v,k,mod)*pow(u,l,mod))%mod
 return NP([data.get(i,0) for i in range(1+max(data.keys(),default=-1))],mod)
