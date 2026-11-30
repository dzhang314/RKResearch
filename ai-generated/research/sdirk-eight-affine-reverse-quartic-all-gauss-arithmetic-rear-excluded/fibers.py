from pathlib import Path
import json
from itertools import product
from collections import Counter
from math import prod
from flint import fq_default_ctx,fmpz_mod_poly_ctx,fq_default_poly_ctx,nmod_mpoly_ctx,nmod_poly
PDEF=json.loads((Path(__file__).resolve().parent.parent/'sdirk-eight-clean-front-universal-fifth-clock/polynomials.json').read_text())
def det(M):
 if len(M)==1:return M[0][0]
 return sum(((-1)**j*z*det([r[:j]+r[j+1:] for r in M[1:]]) for j,z in enumerate(M[0])),M[0][0]*0)
def hor(cs,t):
 z=t*0
 for c in cs[::-1]:z=z*t+c
 return z
def fib(p,v,be,fr):
 K=nmod_mpoly_ctx.get(('u','g'),p);u,g=K.gens();q=nmod_poly([0,1],p);L=[1,-20,90,-140,70];c3=list(map(int,(nmod_poly(L,p)//(q-be)).coeffs()));la=lambda x:hor(L,x);ca=lambda x:hor(c3,x);a=(2+2*v)%p;b=(2-2*v if fr else 3+4*v)%p;m=(0 if fr else (1+6*v)*pow(2,-1,p))%p;ha=(a-1)*pow(2,-1,p)%p;hb=(b-1-m)*pow(2,-1,p)%p;Q=lambda z:hb*(g*b-z)*la(g*a)+ha*(z-g*a)*la(g*b)
 x=1-g;c=x-g*u;d=x-2*g*u;k=1+2*u-u*u;H=-2+u+4*u*u-u**3;J=2+3*u-12*u*u+4*u**3
 aa=ca(c)*Q(x)-k*ca(x)*Q(c);bb=H*ca(d)*Q(x)+k*J*ca(x)*Q(d);P1=aa//u;P2=bb//u;P3=(H*ca(d)+2*J*ca(c)-k*J*ca(x))//(u*u)
 uni=lambda w:nmod_poly([int(w.to_dict().get((0,j),0)) for j in range(w.degrees()[1]+1)],p)
 out={}
 for nm,A,B in [('N',P1,P3),('9',c-be,P2),('8',P1,d-be)]:
  RR=uni(A.resultant(B,0));G,r0=divmod(RR,q);assert not r0 and G.degree()=={'N':29,'9':12,'8':9}[nm] and G.gcd(G.derivative()).degree()==0;D=Counter();rows=[]
  for gf,n in G.factor()[1]:
   deg=gf.degree();F=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,gf.coeffs()))));U=fq_default_poly_ctx(F);gu=F.gen() if deg>1 else F(-int(gf[0]));Z=U.gen();zero=F(0);one=F(1);ep=lambda h:sum((int(v0)*gu**j*Z**i for (i,j),v0 in h.to_dict().items()),Z*0)
   aa,bb=ep(A),ep(B);ds=aa.gcd(bb);D['gap',n,aa.degree(),bb.degree(),ds.degree()]+=deg
   assert ds.degree()==1 and (aa.degree(),bb.degree())=={'N':(2,3),'9':(1,5),'8':(2,1)}[nm]
   w=-ds[0]/ds[1];xx=1-gu;cc0=xx-gu*w;dd0=xx-2*gu*w;qs0=lambda z:hb*(gu*b-z)*hor(L,gu*a)+ha*(z-gu*a)*hor(L,gu*b)
   Lx=hor(L,xx);qr=nmod_poly(L,p).roots();guard={'head Gauss':hor(L,gu*a)*hor(L,gu*b),'tail10 Gauss':Lx,'q slope':ha*hor(L,gu*b)-hb*hor(L,gu*a),'global pole Gauss':__import__('math').prod((qs0(F(t)) for t,n in qr),start=one),'u':w,'k':1+2*w-w*w,'J':2+3*w-12*w*w+4*w**3,'H':-2+w+4*w*w-w**3}
   D['failedG',tuple(nm for nm,val in guard.items() if val.is_zero())]+=deg
   witness=int((prod(guard.values(),start=one)*aa[aa.degree()]*bb[bb.degree()]).norm())%p;assert witness
   AF,BF,HH,II=map(F,(a,b,ha,hb));qh=lambda z:qs0(z)/(gu*HH*II*(BF-AF));hc=-(Z**3/3-Z**2-(AF+BF)*(Z*Z/2-Z)+AF*BF*(Z-1))/(-4*one/3+2*(AF+BF)-2*AF*BF)
   S4,rem=divmod(hor(L,gu*Z)-qh(gu*Z)*hc,(Z-AF)*(Z-BF));assert rem.is_zero();D['fourth',S4.degree()]+=deg;assert S4.degree()==2 and S4.gcd(S4.derivative()).degree()==0;witness=witness*int(S4[2].norm())%p
   for sf,sn in S4.factor()[1]:
    sd=sf.degree()
    if sd==1:M=F;R=U;lift=lambda a:a
    else:
     M=fq_default_ctx(p,deg*sd,var='e');R=fq_default_poly_ctx(M);z0=R(list(map(int,gf.coeffs()))).roots()[0][0];lift=lambda a:hor(list(map(int,a.to_list())),z0)
    sr=R([lift(a) for a in sf.coeffs()]).roots();Y=R.gen();assert len(sr)==sd;kb=1+2*w-w*w;Hh=-2+w+4*w*w-w**3;Jj=2+3*w-12*w*w+4*w**3;rm=kb if nm=='9' else -kb*Jj/Hh
    gg,xx,c9,c8,ga,gb,k7,tt,rmark=map(lift,(gu,xx,cc0,dd0,gu*AF,gu*BF,kb,hor(c3,xx)/qh(xx),rm))
    for st,_ss in sr:
     PP=Y*0
     for i,j,k,t,n0,d0 in PDEF['Star' if fr else 'Arith']:PP+=M(n0)/d0*(v if t else 1)*gg**j*st**k*Y**i
     assert not (gg*st-be).is_zero() and not PP(M(be)/gg).is_zero() and PP.degree()==2;D['no fourth or fifth mark']+=deg
     mat=[]
     for xi,_ in qr:
      tx=int(xi)
      if nm=='N' and tx==be:continue
      zeta=M(tx);ql=lift(qh(F(tx)));ww=sum((M(L[j])/(j-i)*zeta**i for i in range(4) for j in range(i+1,5)),M(0));V=(zeta-ga)*(zeta-gb)*(zeta-gg*st)*(zeta-xx)*ww*(zeta-gg*Y)
      if nm=='N':
       V*=(zeta-c8)*(zeta-c9);mat.append([V,R([ql*ql]),zeta*V])
      else:
       V*=zeta-(c8 if nm=='9' else c9);larg=ql*((M(int(nmod_poly(L,p).derivative()(tx)))/rmark if tx==be else 0)-tt*ql);mat.append([V,zeta*V,R([larg]),zeta*zeta*V])
     N=det(mat);nd=N.degree();assert nd==(2 if nm=='N' else 3) and PP.gcd(N).degree()==0;D['full paid nodal resultant',PP.degree(),nd,0]+=deg
     sy=[[PP[2-j+i] if i<=j<=i+2 else M(0) for j in range(nd+2)] for i in range(nd)]+[[N[nd-j+i] if i<=j<=i+nd else M(0) for j in range(nd+2)] for i in range(2)]
     proof=det(sy)*PP[2]*N[nd]*(gg*st-be)*PP(M(be)/gg);assert not proof.is_zero();witness=witness*int(proof.norm())%p
   assert witness;rows.append((gf,witness))
  print('original finite arithmetic Gaussian placement sections',p,v,be,fr,nm,G.degree(),sorted(D.items(),key=lambda x:str(x[0])),flush=True);out[nm]=(G/G.leading_coefficient(),rows)
 return out
