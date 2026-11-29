"""Independent 1783 calculation: solve the four monic moment equations directly with a Hilbert inverse."""
from pathlib import Path
from importlib.util import spec_from_file_location,module_from_spec
import sys
sys.dont_write_bytecode=True
di=Path(__file__).resolve().parent
def get(name,packet,base):
 ss=spec_from_file_location(name,di.parent/packet/base);m=module_from_spec(ss);ss.loader.exec_module(m);return m
ph=get('physical','sdirk-eight-silent-eighth-star-four-gauss-contacts','independent.py')
prev=get('clocks','sdirk-eight-silent-eighth-entire-star-finite','direct.py')
from factor import small
from itertools import combinations
from flint import nmod_mpoly_ctx
from hashlib import sha256
p,A,B,ha,hb,iv,P,Z,L4,L3,interp=map(lambda n:getattr(ph,n),('p','A','B','ha','hb','iv','P','Z','L4','L3','interp'))
G0=P([17,-825,20170,-320520,3616560,-30205800,190510800,-912794400,3303417600,-8812944000,16130016000,-16595712000,4741632000])
SG=P([587,1240,996,889,819,1427,1318,992,786,17,9,1602])
hilbert=[[16,-120,240,-140],[-120,1200,-2700,1680],[240,-2700,6480,-4200],[-140,1680,-4200,2800]]
assert all(sum(hilbert[i][k]*iv(k+j+1) for k in range(4))%p==int(i==j) for i in range(4) for j in range(4))
def point(g,s):
 sdata=prev.point(g,s)
 if sdata is None:return
 M=ph.assemble(g,s);Y=(A,B,s,(3*s-1)*iv(2)%p);en=[g*q%p for q in Y];a,b,q,q5=en;y=Y[-1];h=ph.HH(s);x=(1-g)%p;c=(x-g*ph.u)%p
 LL=interp((A,B),[int(L4(a))*iv(ha),int(L4(b))*iv(hb)])
 D=(int(L4(q))-int(LL(s))*h)*iv((s-A)*(s-B))%p
 def read(hh):
  b0,b1,b2=y-1-2*hh,y*y*iv(2)-y-2*hh,y**3*iv(3)-y*y-4*hh*iv(3)
  qs=[(b2-(bb+cc)*b1+bb*cc*b0)*iv((aa-bb)*(aa-cc))%p for aa,bb,cc in ((A,B,s),(B,s,A),(s,A,B))]
  return (D*sum(a*h0 for a,h0 in zip(qs,(ha,hb,h)))-iv(4)*(int(L4(q5))-int(LL(y))*hh))%p
 ee=4*(read(1)-read(0))%p;mm=-4*read(0)%p
 if not ee or not mm:return
 hs=[ha,hb,h,mm*iv(ee)%p];omega=g**3*ph.van(Y)*h*h*mm*mm%p
 W=[]
 for S in (Z*L4,-L4,L3):
  m=[sum(pow(e,k,p)*int(S(e))*iv(h0*h0*ph.prod(e-f for f in en if f!=e)) for e,h0 in zip(en,hs))%p for k in range(4)]
  V=P([sum(a*b for a,b in zip(r,m)) for r in hilbert])
  W.append(P([omega*(int(L4(x))*int(V(c))-int(L4(c))*int(V(x)))]))
 r0=prev.det(M[0],M[4],W);r1=prev.det(M[3],M[4],W)
 return (sdata[1],r0,r1,prev.det(M[0],M[1],M[2]),prev.det(M[0],M[1],M[3]))
def mono(v):
 x=Z
 return P([int(v.get((i,0,0),0)) for i in range(max(k[0] for k in v)+1)])
def run():
 X=nmod_mpoly_ctx.get(('g','s','z'),p);gc,s,z=X.gens()
 xs=[];panel=[]
 for g in range(1,p):
  if len({g*A%p,g*B%p,(1-g)%p,(1-g*(1+ph.u))%p})!=4:continue
  ys,rr=prev.setup(lambda s:point(g,s),50)
  all0=[prev.checked(ys,[r[0] for r in rr],21)]
  all0 += [prev.checked(ys,[int(r[k][j]) for r in rr],d) for k,n,d in [(1,1,38),(2,2,46)] for j in range(n+1)]
  all0.append(prev.checked(ys,[prev.point(g,v)[0] for v in ys],15))
  all0 += [prev.checked(ys,[int(r[k][j]) for r in rr],23) for k,n in [(3,3),(4,4)] for j in range(n+1)]
  xs.append(g);panel.append(all0)
  if len(xs)==52:break
 inp=[];off=0
 for ng,ns,nz in [(44,21,0),(38,38,1),(49,46,2),(31,15,0),(30,23,3),(29,23,4)]:
  ds={}
  for j in range(nz+1):
   for k in range(ns+1):
    c=prev.checked(xs,[int(row[off+j][k]) for row in panel],ng)
    for i,v in enumerate(c.coeffs()):ds[i,k,j]=int(v)
  h=X.from_dict(ds);assert h.degrees()==(ng,ns,nz);inp.append(h);off+=nz+1
 J,A0,V0,N,T3,T4=inp;Sh=X.constant(0)
 for j,k,l,a,b in small:Sh+=(a*iv(b)*pow(ph.u,j,p)%p)*gc**k*s**l
 U=mono(Sh.resultant(J,1).to_dict());K,rem=divmod(U,Z**10*G0**3);assert not rem and K.degree()==275
 Q=A0.resultant(V0,2);q=mono(Sh.resultant(Q,1).to_dict());lc=mono({(i,0,0):v for (i,j,k),v in Sh.to_dict().items() if j==3})
 q*=lc**(122-Q.degrees()[1]);q%=K
 Big,rem=divmod(N,Sh);assert not rem and Big.degrees()==(22,12,0)
 H0=mono(Big.resultant(J,1).to_dict());P0=mono(Big.resultant(Q,1).to_dict());lB=mono({(i,0,0):v for (i,j,k),v in Big.to_dict().items() if j==12})
 rr=H0.gcd(P0*lB**(122-Q.degrees()[1]));print("remaining component full primary",H0.degree(),"raw monic common degree",rr.degree(),flush=True)
 xt=T3.resultant(T4,2);cap=rr.gcd(mono(Big.resultant(xt,1).to_dict())*lB**(161-xt.degrees()[1]));print('with original raw pair, joint degree',cap.degree(),'G0 overlap',cap.gcd(G0).degree(),flush=True);assert cap.gcd(G0)==1
 G=X.from_dict({(i,0,0):int(x) for i,x in enumerate(G0.coeffs())});sg=X.from_dict({(i,0,0):int(x) for i,x in enumerate(SG.coeffs())})
 h=sum((int(v)*gc**k*sg**l for (k,l,z),v in Sh.to_dict().items()),X.constant(0));assert not h%G
 cc,rem=divmod(Sh-h,s-sg);assert not rem;cc%=G;r=mono(cc.resultant(J,1).to_dict())%G0
 for tag,h,y in [('regular',K,q),('exceptional',G0,r)]:
  one,a,b=h.xgcd(y);assert one==1 and a*h+b*y==1
  dig=sha256((';'.join(','.join(str(int(c)) for c in q.coeffs()) for q in (h,y,a,b))).encode()).hexdigest()
  print('direct monic moments',p,tag,(h.degree(),int(h.leading_coefficient())),(y.degree(),int(y.leading_coefficient())),'digest',dig)
 print('52 diagonals x 50 physical fourth clocks, with held-out evaluations; inverse Hilbert operator verified on all 16 entries.')
if __name__=='__main__':run()
