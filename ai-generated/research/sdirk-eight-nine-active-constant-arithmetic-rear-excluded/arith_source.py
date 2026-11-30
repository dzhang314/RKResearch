from pathlib import Path
import sys
PACK=Path(__file__).resolve().parent
sys.path.insert(0,str(PACK.parent/'sdirk-eight-nine-active-constant-star-rear-excluded'))
from original import *
def common(fr):
 A=2+2*v;B=2-2*v if fr else 3+4*v;m=zero if fr else (1+6*v)/2;ha=(A-1)/2;hb=(B-1-m)/2;L=lambda z:Hor([1,-20,90,-140,70],z);M=lambda z:Hor([-1,12,-30,20],z);LA,LB,MA,MB=[F(can(g*t)) for F,t in ((L,A),(L,B),(M,A),(M,B))];H=can(LA*LB);V=can((B-A)*H);z0=lambda Y:can(ha*LB*(B-Y)+hb*LA*(Y-A));z1=lambda Y:can(MA*LB*(B-Y)+MB*LA*(Y-A));Z0=lambda Y:can(ha*LB*(g*B-Y)+hb*LA*(Y-g*A));Z1=lambda Y:can(MA*LB*(g*B-Y)+MB*LA*(Y-g*A));hs=div(-(s**3/3-s*s-(A+B)*(s*s/2-s)+A*B*(s-1)),-4*one/3+2*(A+B)-2*A*B);sAB=can((s-A)*(s-B));Den=div(can(V*M(g*s)-z1(s)*L(g*s)),sAB);Num=div(can(V*hs-z0(s)*L(g*s)),sAB);sig=div(can((hb*LA-ha*LB)*Den-(MB*LA-MA*LB)*Num),can(g*H));de=div(Den,g*g);hp=div(can(Z0(X)*L(X)*Den+Num*can(g*V*M(X)-Z1(X)*L(X))),can(g*H));hden=div(can(g*V*Den),can(g*H));x=1-g;c=x-g*w;d=x-2*g*w;k=1+2*w-w*w;H3=-2+w+4*w*w-w**3;J=2+3*w-12*w*w+4*w**3;l=L(X);hx,hc,hd=[ev(hp,0,t) for t in (x,c,d)];T=div(can(H3*hd+2*J*hc-k*J*hx),w*w);Vq=can(k*J*L(x)*(X-c)*(X-d)-2*J*L(c)*(X-x)*(X-d)-H3*L(d)*(X-x)*(X-c));rho=can(2*g*w*J*((X-c)*k*hx+(x-X)*hc));G3=(X-x)*(X-c)*(X-d);K4,res=divmod(can(hp*Vq-l*rho),G3);assert ev(res,0,x)==0 and ev(res,0,c)==0 and res.degrees()[0]<=2
 ka,kb=ev(K4,0,g*A),ev(K4,0,g*B);Z=can((B-A)*g*ha*hb*hden*K4-hp*(hb*(g*B-X)*ka+ha*(X-g*A)*kb));Z=div(Z,can((X-g*A)*(X-g*B)));Fs=ev(Z,0,g*s);F=primitive(div(Fs,can(g*w*w*de)));U=div(Z-Fs,X-g*s);U=primitive(div(ev(U,0,g*X),w*w));T=primitive(T);E=cv(front0(fr));assert T.degrees()[1:4]==(6,11,3) and F.degrees()[1:4]==(9,14,5);print('arithmetic original source',fr,T.degrees(),F.degrees(),U.degrees(),flush=True)
 return T,F,U,E,{'sig':sig,'den':de,'num':Num,'q21':cv(singular(fr)),'q4':can(hb*LA-ha*LB),'g':g,'H':H}
@lru_cache(None)
def rawsource(fr):return common(fr)
def modbase(q,p,sg):
 K=nmod_mpoly_ctx.get(('u','g','s'),p);d={}
 for (i,h,j,k,t),a in q.items():assert i==0;m=(h,j,k);d[m]=(d.get(m,0)+a*(sg if t else 1))%p
 return K.from_dict(d)
def recover(a,b,idx,grades,d1,nr):
 # Input forms intbasis, determinant eliminated idx (0=u or 1=s), expected output coordinates (g,s).
 aa,bb=grades;bn=(1<<9)*factorial(aa+bb)*sum(abs(z)*(2 if m[-1] else 1) for m,z in a.items())**bb*sum(abs(z)*(2 if m[-1] else 1) for m,z in b.items())**aa
 A=[0]*nr;B=[0]*nr;M=1;ps=0;cw=lambda a,p,t:modbase(a,p,t) if idx==0 else modbasis(a,p,t)
 for p,proof,sg in proth():
  vals=[]
  for v0 in (sg,-sg):
   pa,pb=cw(a,p,v0),cw(b,p,v0);assert pa.degrees()[idx]==aa and pb.degrees()[idx]==bb;c=pa.resultant(pb,idx).to_dict();q=[0]*nr
   for m,z in c.items():
    if idx==0:r,j,k=m;assert r==0
    else:j,k=m;assert k==0
    assert 0<=j*d1+k<nr and k<d1;q[j*d1+k]=int(z)
   vals.append(q)
  ivm=pow(M,-1,p);i2=pow(2,-1,p);i2s=pow(2*sg,-1,p)
  for j,(x,y) in enumerate(zip(*vals)):
   A[j]+=M*((((x+y)*i2-A[j])*ivm)%p);B[j]+=M*((((x-y)*i2s-B[j])*ivm)%p)
  M*=p;ps+=1
  if M>2*bn:break
 assert M>2*bn;out=[]
 for a in (A,B):
  z=[x if 2*x<=M else x-M for x in a];assert max(map(abs,z))<=bn;out.append(z)
 co=gcd(*out[0],*out[1]);d={}
 for t,cs in enumerate(out):
  for i,z in enumerate(cs):
   if z:j,k=divmod(i,d1);d[(0,0,j,k,t)]=z//co*(2 if t else 1)
 return C.from_dict(d),(ps,M.bit_length(),bn.bit_length())
@lru_cache(None)
def fourth(fr):
 T,F,U,E,vs=rawsource(fr);raw,dat=recover(intbasis(T),intbasis(F),0,(6,9),58,184*58);assert dat==((11,628,623) if fr else (14,799,745)) and raw.degrees()[2:4]==(183,52);P=primitive(div(raw,can(g**34*vs['sig']**5)));assert P.degrees()[2:4]==(119,42);print('arithmetic original 3-coordinate projection, genuine paid fourth',fr,dat,raw.degrees(),P.degrees(),flush=True);return P
@lru_cache(None)
def diagonal(fr):
 S=fourth(fr);E=rawsource(fr)[3];Q,dat=recover(intbasis(S),intbasis(E),1,(42,11),1,2570);assert dat==((139,7928,7900) if fr else (211,12038,12008)) and Q.degrees()[2]==2569;print('arithmetic original diagonal',fr,dat,Q.degrees(),flush=True);return Q
