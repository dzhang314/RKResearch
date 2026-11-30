"""Exact original-field upper support and fixed rational boundary multiplicity by certified integer height, checked split primes and fixed quadratic norm, not a one-prime degree guess."""
from globalparts import *
def wr(a,h):
 while a and a.degrees()[3]>=9:
  j=a.degrees()[3];a=rd(a-cz(a,3,j)*rr**(j-9)*h)
 return a
def fixedres(q,k,Z):
 a,b,c=q[2],q[1],q[0];ac=Z(a,c);t=[2*iY,-b]
 for j in range(2,5):t.append(rd(Z(-b,t[-1])-Z(ac,t[-2])))
 AA=[iY,a];CC=[iY,c]
 for j in range(2,5):AA.append(Z(AA[-1],a));CC.append(Z(CC[-1],c))
 R=zY
 for i in range(5):
  R=rd(R+Z(Z(k[i],k[i]),Z(AA[4-i],CC[i])))
  for j in range(i+1,5):R=rd(R+Z(Z(k[i],k[j]),Z(Z(CC[i],AA[4-j]),t[j-i])))
 return R
@lru_cache(None)
def primary_inner(fr,re):
 q,b0,b1,c0,c1,Q5,cor,K=pieces(fr,re);g=gg-3*rr;h=Az(K,2,g);h=rd(h*invc(cz(h,3,9)));assert h.degrees()[3]==9
 U=lambda m:wr(Az(m,2,g),h);mul=lambda a,b:wr(rd(a*b),h);b0,b1,q=map(U,(b0,b1,q));aa,bb,cc=[U(cz(Q5,5,j)) for j in range(3)]
 k=rd(mul(aa,mul(b1,b1))-mul(bb,mul(b0,b1))+mul(cc,mul(b0,b0)));assert q.degrees()[4]==2 and k.degrees()[4]==4;f=fixedres([cz(q,4,i) for i in range(3)],[cz(k,4,i) for i in range(5)],mul)
 assert h.degrees()[3]==9 and f.degrees()[3]==8
 return h,f
from math import lcm,factorial
from hashlib import sha256
def proths():
 for k in range(2**17+1,2**21,2):
  p=(k<<40)+1
  for a in (3,5,7,11,13,17,19,23,29,31):
   if pow(a,(p-1)//2,p)==p-1:
    assert (1<<40)**2>p
    z=pow(a,(p-1)//8,p);d=(z+pow(z,-1,p))%p
    assert d*d%p==2;yield p,a,d;break
def basepol(m):
 a=m.to_dict();den=1
 for (v,uu,g,w,s,y),c in a.items():assert v in (0,1) and not (uu or s or y);den=lcm(den,int(c.q)*(2 if v else 1))
 d={(v,t,w):int(c.p)*(den//(int(c.q)*(2 if v else 1))) for (v,uu,t,w,s,y),c in a.items()};return d,den,sum(map(abs,d.values()))
def redbase(data,p,a):
 C=nmod_mpoly_ctx.get(('T','w'),p);u={}
 for (v,t,w),b in data.items():e=t,w;u[e]=(u.get(e,0)+b*(a if v else 1))%p
 return C.from_dict(u)
def height(fr,re):
 H,F=primary_inner(fr,re);h,hd,Lh=basepol(H);f,fd,Lf=basepol(F);assert not any(e[0] for e in h);m=H.degrees()[3];n=F.degrees()[3];bound=(1<<(m//2))*factorial(m+n)*Lh**n*Lf**m
 # For exact order at T0=3/2, translate integral polynomial by T=(Y+3)/2 and clear by 2^nominal_degree.
 d=1008 if re=='star' else 1224;orig_cap=H.degrees()[3]*F.degrees()[2]+F.degrees()[3]*H.degrees()[2];b0=2*bound*(5**orig_cap if re=='arithmetic' else 1);print('height support',fr,re,'bound bits',bound.bit_length(),b0.bit_length(),'nominal',orig_cap,'den bits',hd.bit_length(),fd.bit_length(),flush=True);P=1;pr=[]
 for p,a,root in proths():
  if (hd*fd)%p==0:continue
  h0=redbase(h,p,root);X=nmod_poly([0,1],p);t0=3*pow(2,-1,p)%p;obs=[]
  for v in ([root,-root] if any(e[0] for e in f) else [root]):
   f0=redbase(f,p,v);F0=h0.resultant(f0,1);dic=F0.to_dict();pol=nmod_poly([int(dic.get((i,0),0)) for i in range(1+F0.degrees()[0])],p)
   assert pol.degree()<=d
   if re=='arithmetic':
    q0=(X-t0)**(12 if fr=='star' else 8);assert (pol%q0).is_zero()
   obs.append(pol.degree())
  pr.append((p,a,root,obs));P*=p
  if P>b0:break
 assert P>b0
 print('height complete',fr,re,len(pr),P.bit_length(),b0.bit_length(),sha256(str(pr).encode()).hexdigest(),flush=True)
 return h,hd,f,fd,d,pr,b0.bit_length()
if __name__=='__main__':
 for fr,re in itertools.product(('star','arithmetic'),repeat=2):height(fr,re)
