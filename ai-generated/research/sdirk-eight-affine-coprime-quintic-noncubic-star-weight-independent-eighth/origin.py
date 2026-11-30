"""Four true star equations only; the historical fifth (weight-equality) equation is never called."""
from pathlib import Path
import sys
from functools import reduce,lru_cache
from itertools import combinations
from math import lcm
here=Path(__file__).resolve().parent;par=here.parent/'sdirk-eight-silent-one-eight-reverse-live-affine-coprime-quintic-silent8-star-noncubic-closed'
sys.path.insert(0,str(par));sys.dont_write_bytecode=True
import check_noncubic_closed as old
from flint import fmpq_mpoly_ctx as QC,nmod_mpoly_ctx as MC,fmpq as Q,fmpq_poly as QP,fmpz_poly as ZP,nmod_poly as NP,fmpz_mpoly_ctx
C=QC.get(('g','s','u'));G,S,U=C.gens();phi=U**3-4*U**2-U+2;rd=lambda z:z%phi
xc=lambda z:C.from_dict({(g,0,u):a for (u,g),a in z.to_dict().items()})
def monic(a):
 N=a.degrees()[0];c=QP([a.to_dict().get((N,0,j),0) for j in range(3)]);d,b,_=c.xgcd(QP([2,-1,-4,1]));assert d==1;return rd(a*C.from_dict({(0,0,j):c for j,c in enumerate(b.coeffs())}))
def dg(a,b):
 assert monic(b)==b;na,nb=a.degrees()[0],b.degrees()[0];q=C.constant(0);v=a
 for i in range(na-nb,-1,-1):
  h=C.from_dict({(i,j,k):c for (g,j,k),c in v.to_dict().items() if g==i+nb});q+=h;v=rd(v-h*b)
 assert v.is_zero() and rd(q*b)==a;return q
def tr(q,j):
 d=q.to_dict();v={i for i,u,g,r,s in d};assert len(v)==1;return C.from_dict({(g,s,u):a for (i,u,g,r,s),a in d.items() if r==j})
@lru_cache(None)
def originals():
 (H,J,_,_,_),(Ut,W,d0,d1,d2),hd,ss=old.gates();C0,X0,V,delta,la,lb,a,b,x,c,k,ell,R=hd;F,K,D,H4,yy=ss;g,s,red=old.g,old.s,old.red;Af,Bf=old.quo(a,g,2),old.quo(b,g,2);E=(s-Af)*(s-Bf);R5=old.at(R,4,g*yy)
 M4=old.quo(red(V*X0*(g*s-old.r)*old.ev(old.L4,g*s)-H4*old.at(R,4,g*s)),red(E),4);sec=old.quot_any(red(old.at(M4,4,yy)-M4),red(yy-s));M5=red(Ut*sec-W*R5);cross0=red((x-a)*(x-b)*(c-a)*(c-b))
 raw=[H,J,M4,M5];pads=[g,g,red(g**3*cross0),red(g**3*cross0)];inp=[old.quot_any(q,d) for q,d in zip(raw,pads)];assert all(red(q*d)==a for q,d,a in zip(inp,pads,raw));assert [q.degrees()[2:] for q in inp]==[(13,2,3),(17,2,5),(17,2,4),(21,2,6)]
 _,_,tail,_,_=old.model('star');E0=tail[1];t19=monic(xc(old.tail19()));a9=monic(xc(old.leading9()));cross=monic(tr(cross0,0))
 rows=[[tr(q,j) for j in range(3)] for q in inp];a3=old.coeff(inp[0],4,3);a1,a2=[old.coeff(inp[0],4,i) for i in (1,2)];B=red(d2*d2*a1-d1*(d2*a2-d1*a3));L=red(old.coeff(a3,3,2)*B-old.coeff(B,3,2)*a3);ex=[[tr(q,j) for j in range(q.degrees()[3]+1)] for q in (C0,E0,X0,a3,B,L)]
 print('four original weight-independent H,J,L,G in (gamma,r,s):', [q.degrees()[2:] for q in inp],flush=True);return [t19,a9,cross],rows,ex
def mixture(rows,reduce_poly):
 z=rows[0][0]*0;det=lambda a,b,c:reduce_poly(sum((c[j]*(a[(j+1)%3]*b[(j+2)%3]-a[(j+2)%3]*b[(j+1)%3]) for j in range(3)),z));cs=[det(*[rows[i] for i in ids]) for ids in combinations(range(4),3)]
 for i,j in combinations(range(4),2):
  a,b,c=rows[i];d,e,f=rows[j];cs.append(reduce_poly((a*f-c*d)**2-(a*e-b*d)*(b*f-c*e)))
 return cs
@lru_cache(None)
def data():
 labels,rows,ex=originals();t19,a9,cross=labels;den=monic(rd(G*cross*t19));cuts=[];powers=[]
 for a in mixture(rows,rd):
  q=dg(a,den);k=min(e[0] for e in q.to_dict());h=q//G**k;assert h*G**k==q;powers.append(k);cuts.append(h)
 assert powers==[0,0,0,0,3,0,0,0,0,1];print('original ten projective coefficient/conic cuts pay gamma * four contacts * T19, gamma extras',powers,'grades',[(q.degrees()[0],q.degrees()[1]) for q in cuts],flush=True);return cuts,labels,rows,ex
def spec(q,p,u):
 T=MC.get(('g','s'),p);d={}
 for (i,j,k),a in q.to_dict().items():
  e=i,j;d[e]=(d.get(e,0)+int(a.p)*pow(int(a.q),-1,p)*pow(u,k,p))%p
 return T.from_dict(d)
def units(z,p):
 assert z.degrees()[1]<=0;d=z.to_dict();return NP([int(d.get((i,0),0)) for i in range(z.degrees()[0]+1)],p)
def mon(q):return q*pow(int(q.leading_coefficient()),-1,q.modulus())
