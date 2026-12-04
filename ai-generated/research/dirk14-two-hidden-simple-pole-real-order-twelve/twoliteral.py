from pinned_tools import *
from flint import fmpq_poly,fmpq
P0=fmpq_poly([-5136,9007,-9546,4875])
class C:
 __slots__=('p',)
 def __init__(s,p=0):
  if isinstance(p,C):s.p=p.p
  elif isinstance(p,fmpq_poly):s.p=p%P0
  elif isinstance(p,R):s.p=fmpq_poly([fmpq(p.numerator,p.denominator)])
  else:s.p=fmpq_poly([p])
 def __add__(a,b):
  if not isinstance(b,(C,R,int,fmpq)):return NotImplemented
  return C(a.p+C(b).p)
 __radd__=__add__
 def __neg__(a):return C(-a.p)
 def __sub__(a,b):return a+(-b)
 def __rsub__(a,b):return b+(-a)
 def __mul__(a,b):
  if not isinstance(b,(C,R,int,fmpq)):return NotImplemented
  return C(a.p*C(b).p)
 __rmul__=__mul__
 def inv(a):
  d,u,_=a.p.xgcd(P0);assert d==1;return C(u)
 def __truediv__(a,b):return a*C(b).inv()
 def __rtruediv__(a,b):return C(b)*a.inv()
 def __pow__(a,n):return C(a.p**n)if n>=0 else a.inv()**(-n)
 def __bool__(a):return bool(a.p)
 def __eq__(a,b):return isinstance(b,(C,R,int,fmpq))and a.p==C(b).p
def qdata(y,F4=None,only=False):
 o=1+y*0;z=o*0;r=o/3;s=2*o/3;x=o/2;t4=13*o/125;hh=[r**3/6,s**3/6];dh=[r,s];fh=[k*k0/2 for k,k0 in zip(dh,hh)];ch=[r*hh[0],s*hh[1]]
 I1=lambda p,t:pp(pri(p),t)
 def weights(nodes,t):
  return [I1(hull(nodes[:j]+nodes[j+1:]),t)/pp(hull(nodes[:j]+nodes[j+1:]),v)for j,v in enumerate(nodes)]
 cn=[z,r,s,o];wn=weights(cn,o);cn2=cn+[x];w2=weights(cn2,x);f1=dot(wn[1:3],hh);fx=dot(w2[1:3],hh);k=(dot(wn,[a**3 for a in cn])-o/4)/f1
 vals=[[],[],[]]
 for cc,tt,f,ww,fs in [(cn,o,f1,wn,[z,*fh,f1]),(cn2,x,fx,w2,[z,*fh,f1,fx])]:
  for u,v0 in zip(vals,[dot(ww[1:3],ch)/f,(dot(ww,[q**4 for q in cc])-tt**5/5)/f,dot(ww,fs)/f]):u.append(v0)
 GH,B,L=[inter([o,x],v0)for v0 in vals]
 def inputs(nodes,marks,t,F,j,U=None,W=None):
  ns=[z]+nodes+[t];fm=[z]+marks+[F];cstar=[z,r,s]+nodes+[t];am=[F*(s-pp(GH,t))/((s-r)*hh[0]),F*(pp(GH,t)-r)/((s-r)*hh[1])]
  def A(v,vh):
   p=inter(ns,v);u=I1(p,t)+dot(am,[t0-pp(p,h0)for t0,h0 in zip(vh,dh)])
   if len(p)>3:u=u+k*F*p[3]
   if len(p)>4:u=u+pp(B,t)*F*p[4]
   if len(p)>5:u=u+(pp(U,t)*F-U[3]*W)*p[5]
   return u
  basis=[]
  if j:
   for i in range(len(ns)):
    basis.append(A([o if i==jj else z for jj in range(len(ns))],[z,z]))
   row=[basis[0]]+am+basis[1:]
  else:row=None
  E=A([p**4 for p in ns],[p**4 for p in dh])-t**5/5-pp(B,t)*F;M=A(fm,fh)-pp(L,t)*F
  Q=A([p**5 for p in ns],[p**5 for p in dh])-t**6/6
  V=A([a*b for a,b in zip(ns,fm)],[a*b for a,b in zip(dh,fh)])
  return E,M,Q,V,row
 ts=[o,x];fs=[f1,fx]
 ea=inputs(ts,fs,y,z,False)[0];eb=inputs(ts,fs,y,o,False)[0];fy=-ea/(eb-ea);qr=inputs(ts,fs,y,fy,True);ts+=[y];fs+=[fy]
 def probe(F):return inputs(ts,fs,t4,F,False)[1]
 a0=probe(z);a1=probe(o);am=probe(-o);ca=(a1+am)/2-a0;cb=(a1-am)/2
 if only:return a0,cb,ca
 qr4=inputs(ts,fs,t4,F4,True);ts+=[t4];fs+=[F4];rs=[wn,w2,qr[4],qr4[4]];U=[];V=[]
 for i in range(4):
  cn=[z,r,s]+ts[:i+1];fv=[z,*fh]+fs[:i+1];U.append((dot(rs[i],[x**5 for x in cn])-ts[i]**6/6)/fs[i]);V.append(dot(rs[i],[t*f for t,f in zip(cn,fv)])/fs[i])
 U,V=inter(ts,U),inter(ts,V);N=hull(ts);H=hull([z]+ts);mf=inter([z]+ts,[z]+fs);mt=inter([z]+ts,[z]+[t*f for t,f in zip(ts,fs)])
 return locals()
def fifth(d,t):
 o,z,U,V,N,H,mf,mt,GH,B,L,hh,dh,fh,k=[d[q]for q in('o','z','U','V','N','H','mf','mt','GH','B','L','hh','dh','fh','k')];r,s=dh;am=[(s-pp(GH,t))/((s-r)*hh[0]),(pp(GH,t)-r)/((s-r)*hh[1])];H0=pp(H,t);HH=pp(pri(H),t);U0=pp(U,t);V0=pp(V,t);B0=pp(B,t);L0=pp(L,t)
 cf=k*H[3]+B0*H[4]+U0-dot(am,[pp(H,r),pp(H,s)])
 def quadratic(p,vh,tt,aa,av):
  # H(t) times the true residual with the new mark F and the independent scaled fifth-moment correction W.
  a=pp(p,t);b=pp(pri(p),t);dc=k*p[3]+B0*p[4]+dot(am,[v-pp(p,i)for v,i in zip(vh,dh)])-aa
  return [H0*b-a*HH,H0*dc+tt*HH-a*cf,tt*cf],[a*U[3]+av*H0,-tt*U[3]]
 af,bf=quadratic(mf,fh,o,L0,z);at,bt=quadratic(mt,[a*b for a,b in zip(dh,fh)],t,V0,V[3])
 hp=[a-t*b for a,b in zip(at,af)];hw=[a-t*b for a,b in zip(bt,bf)];aa=[a*hw[0]for a in af];bb=mul(bf,hp[:2]);K=add(aa,bb,-1);disc=K[1]**2-4*K[0]*K[2];F=-K[1]/(2*K[2]);w=-pp(hp[:2],F)/hw[0];tau=t-F*pp(N,t)/w
 return locals()
def genexact():
 Y=C(fmpq_poly([0,1]));a,b,c=qdata(Y,only=True);E=ext(C,-a/c,-b/c);Z=E(0,1);d=qdata(E(Y),Z);assert not d['qr'][0]and not d['qr'][1]and not d['qr4'][1]
 return E,d
if __name__=='__main__':
 E,d=genexact()
 for t in (R(2,5),R(3,7),R(11,25)):
  out=fifth(d,E(t));print('Fifth mark original resultant discriminant exactly zero',t,not out['disc'],not out['hp'][2],not out['hw'][1])
