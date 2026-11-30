"""Seven unordered unmarked complementary triples; original fixed-content projection on T=g+lambda*w."""
from pathlib import Path
import sys,itertools
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'sdirk-eight-undetected-last-five-fourth-no-sixth-or-terminal-match'))
from mark import *
from flint import fmpq_poly
@lru_cache(None)
def raw(fr,re):
 A,B,m,ha,hb=six(fr)[1][:5];g=gg;w=rr;t=1-g;d=2*g-w if re=='star' else 2*w;tails=[rd(t-d),rd(t-w),rd(t)];N=rd((yy-tails[0])*(yy-tails[1])*(yy-tails[2]));M=[rd(sum(cz(N,5,i)/(i+j+1) for i in range(4))) for j in range(5)];a,b,c,mm,ff=M;D=rd(a*c-b*b);n1=rd(b*c-a*mm);n0=rd(b*mm-c*c);U=rd(D*yy**2+n1*yy+n0);H=rd(D*ff+n1*mm+n0*c);X=rd(g*A);Y=rd(g*B);out={}
 for idx in [(),(0,),(1,),(2,),(0,1),(0,2),(1,2)]:
  if not idx:V=rd(hb*Az(N,5,X)-ha*Az(N,5,Y))
  elif len(idx)==1:
   e=tails[idx[0]];V=rd(hb*(X-e)*Az(U,5,X)-ha*(Y-e)*Az(U,5,Y))
  else:
   i,j=idx;pp=rd(hb*(X-tails[i])*(X-tails[j]));qq=rd(ha*(Y-tails[i])*(Y-tails[j]));b0=rd(pp*X-qq*Y);b1=rd(qq-pp);V=rd(D*b0**2-n1*b0*b1+n0*b1**2)
  out[idx]=V
 return H,U,(D,n1,n0),tails,out
@lru_cache(None)
def tilted(fr,re,la):
 H,U,(D,b,c),ts,spec=raw(fr,re);g=gg-la*rr;C=lambda q:Az(q,2,g);h,d=[C(q) for q in (H,D)];lead=cz(h,3,h.degrees()[3]);assert lead.degrees()[2:]==(0,0,0,0) and lead;h=rd(h*invc(lead));assert h.degrees()[3]==9 and cz(h,3,9)==1;guards=rd(g*d);ve={idx:C(V) for idx,V in spec.items()};return (h,guards,d,*[C(q) for q in (b,c,*ts)]),ve
def rationalparts(f):
 d=f.to_dict();assert all(not (e[1] or any(e[3:])) for e in d);return [fmpq_poly([d.get((v,0,i,0,0,0),0) for i in range(f.degrees()[2]+1)]) for v in range(2)]
def join(f):return Y.from_dict({(v,0,i,0,0,0):a for v,part in enumerate(f) for i,a in enumerate(part.coeffs()) if a})
def power(fr,re,idx):return 4 if (fr,re)==('star','arithmetic') and idx in ((0,1),(0,2)) else 2
@lru_cache(None)
def exact(fr,re,la):
 xx,sp=tilted(fr,re,la);H,K=xx[:2];deg=H.degrees()[3];out={}
 for idx,V in sp.items():
  m=power(fr,re,idx);Ds=rd(H.resultant(V,3));parts=[rationalparts(Ds)];a,b=parts[0];C=a.gcd(b)
  for j in range(1,deg+1):
   J=rd(H.resultant(rd(V+j*K**m),3));l,r=rationalparts(J);parts.append((l,r));C=C.gcd(l).gcd(r)
  assert all(not part%C for pair in parts for part in pair);E=join([q//C for q in (a,b)]);assert rd(E*join([C])-Ds)==0;out[idx]=E;
  print('original fixed-content lift at tilt, front, rear, complement, guard power, raw g+w degree, paid, retained',la,fr,re,idx,m,Ds.degrees()[2],C.degree(),E.degrees()[2],flush=True)
 return out
