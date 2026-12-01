from flint import fmpq_mpoly_ctx, fmpq as Q
from functools import lru_cache
R=fmpq_mpoly_ctx.get(('g','s','y','v'));g,s,y,v=R.gens();o=R.constant(1);z=o-1;jv=v*v-Q(1,2);jy=y**3-9*y*y+18*y-6
def cf(f,i,n):return R.from_dict({tuple(0 if j==i else e for j,e in enumerate(k)):a for k,a in f.to_dict().items() if k[i]==n})
def sub(f,i,t):return sum((cf(f,i,n)*t**n for n in range(f.degrees()[i]+1)),z)
def quo(a,b):h,rm=divmod(a,b);assert not rm;return h
@lru_cache(None)
def orig(cubic):
 star=True
 A=2+2*v;B=2-2*v if star else 3+4*v;m=z if star else (1+6*v)/2;a=(A-1)/2;b=(B-1-m)/2;can=lambda q:q%jv
 def div(a0,b0):
  a0=can(a0);b0=can(b0);bc=cf(b0,3,0)-v*cf(b0,3,1);return can(quo(can(a0*bc),can(b0*bc)))
 be=g*y
 L=lambda t:can((1+t*(-20+t*(90+t*(-140+70*t))))/70);l1=lambda t:t-Q(1,2);l2=lambda t:can(t*t-t+Q(1,6));l3=lambda t:can(t**3-Q(3,2)*t*t+Q(3,5)*t-Q(1,20));K=lambda t:can(1+12*l1(t)*l1(be)+180*l2(t)*l2(be)+2800*l3(t)*l3(be))
 la,lb,ka,kb=L(g*A),L(g*B),K(g*A),K(g*B);cl=can(a*kb-b*ka);ck=can(b*la-a*lb);D=can(la*kb-lb*ka);C=lambda t:can(cl*L(t)+ck*K(t));SS=can((s-A)*(s-B))
 h=div(-(s**3/3-s*s-(A+B)*(s*s/2-s)+A*B*(s-1)),-Q(4,3)+2*(A+B)-2*A*B)
 q=div(B*(s-1-2*h)-(s*s/2-s-2*h),B-A);qb=can(s-1-2*h-q);t4=can(s**3-s**4/4+2*h+A**3*q+B**3*qb);al4=can(h+a*q+b*qb)
 ta=can(A**3-A**4/4+2*a);tb=can(B**3-B**4/4+2*b+m*A**3)
 rr=lambda Z,za,zb:div(a*b*(B-A)*Z-h*(b*(B-s)*za+a*(s-A)*zb),SS)
 dl,dt,dh=(rr(L(g*s),la,lb),rr(t4,ta,tb),rr(al4,a,b+m*a));E=div(C(g*s)-D*h,SS*g)
 # Interpolate true row-five donor values as quadratics at A,B,s; true fifth h is zero.
 E3=lambda x:can((x-A)*(x-B)*(x-s));F=[y-1,y*y/2-y,y**3/3-y*y];pow3=[can(A*B*s),can(-A*B-A*s-B*s),can(A+B+s)]
 tc=can(y**3-y**4/4+sum((f*p for f,p in zip(F,pow3)),z))
 # h4 agrees with a,b by exact chronology, and matches its actual fourth at s.
 assert can(sub(h,1,A)-a)==z and can(sub(h,1,B)-b)==z
 hc=can(sum((w*cf(h,1,i) for i,w in enumerate(F)),z)+cf(h,1,3)*sum((f*p for f,p in zip(F,pow3)),z))
 M=can(dt*hc-dh*tc);T=can(dl*tc-dt*L(be));W=can(dl*hc-dh*L(be));shape=div(M,jy*(3*s-2*y-1)) if star else M
 if star:assert shape.degrees()[:3]==(0,0,0) and shape and dt.degrees()[:3]==(0,0,0) and dt
 # Due to symmetry both complete star front equations, divided by an overall scalar, are rational.
 def rat(f):
  alpha=cf(f,3,0);br=cf(f,3,1)
  if not alpha:return br
  if not br:return alpha
  raise AssertionError(f.degrees())
 def prep(f,grade=False):
  f=rat(f) if star else f
  return f%jy if cubic else (sub(f,2,(3*s-1)/2) if star else f)
 E,T,W,cl,ck,D,Lb,Cb=map(prep,(E,T,W,cl,ck,D,L(be),C(be)));print('original marked fifth head',cubic,star,E.degrees(),T.degrees(),flush=True)
 if not star:return E,T,W,M
 # Resultant computed before reduction in the monic cubic, or after the affine substitution.
 raw=E.resultant(T,1);raw=raw%jy if cubic else raw
 assert raw.degrees()[0]==(26 if cubic else 74)
 if cubic:
  # C(beta) has one genuine g; at fixed Y regularity and rank are separately proved.
  gd=quo(Cb,g);aa,bb,cc=[cf(gd,2,i) for i in range(3)];cols=[[(cf((gd*y**i)%jy,2,j)) for j in range(3)] for i in range(3)]
  aa,bb,cc=cols;hh=bb[1]*cc[2]-bb[2]*cc[1]+(cc[1]*aa[2]-cc[2]*aa[1])*y+(aa[1]*bb[2]-aa[2]*bb[1])*y*y
  Mgd=(gd*hh)%jy;assert Mgd.degrees()[2]==0;fine=quo((raw*hh)%jy,Mgd);assert (gd*fine)%jy==raw and fine.degrees()[0]==17
 else:fine=raw
 print('original marked fifth diagonal and retained degree',cubic,raw.degrees()[0],fine.degrees()[0],flush=True)
 return fine,E,T,cl,ck,D,Lb,Cb
if __name__=='__main__':
 for k in (True,False):orig(k)
