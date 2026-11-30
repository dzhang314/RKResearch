from flint import nmod_poly,fq_default_ctx,fq_default_poly_ctx
from itertools import product
from math import prod
from collections import Counter
from pathlib import Path
import json
PDEF=json.loads((Path(__file__).resolve().parent.parent/'sdirk-eight-clean-front-universal-fifth-clock/polynomials.json').read_text())
def det(M):
 if len(M)==1:return M[0][0]
 return sum(((-1)**j*z*det([r[:j]+r[j+1:] for r in M[1:]]) for j,z in enumerate(M[0])),M[0][0]*0)
def hor(cs,t):
 z=t*0
 for c in cs[::-1]:z=z*t+c
 return z
from flint import fmpz_mod_poly_ctx
def pilot(p,v,be,fr,tm,ga):
 I=lambda a:pow(a,-1,p);X=nmod_poly([0,1],p);one=X*0+1;L=1-20*X+90*X**2-140*X**3+70*X**4;W=nmod_poly([sum(int(L[j])*I(j-i) for j in range(i+1,5))%p for i in range(4)],p);C=(L//(X-be))*I(70)
 A=(2+2*v)%p;B=(2-2*v if fr else 3+4*v)%p;m=(0 if fr else (1+6*v)*I(2))%p;a=(A-1)*I(2)%p;b=(B-1-m)*I(2)%p
 ca=lambda x:hor(C.coeffs(),x);la=lambda x:hor(L.coeffs(),x);qa=lambda z: b*(X*B-z)*la(X*A)+a*(z-X*A)*la(X*B)
 x=1-X;r3=4*X-be;d=2*(x-X)-be;K=X**2+2*X*(x-be)-(x-be)**2
 G=X*X*ca(d)*qa(x)-K*ca(x)*qa(d) if tm else ca(x)+X**2*(x-r3)
 if tm:
  G,cut=divmod(G,x-2*X-be);assert not cut
 assert G.degree()==(9 if tm else 3) and G.gcd(G.derivative()).degree()==0;msg=Counter();msg['original retained diagonal grade',G.degree()]+=1;rows=[]
 for gf,n in G.factor()[1]:
  dg=gf.degree();F=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,gf.coeffs()))));U=fq_default_poly_ctx(F);g=F.gen() if dg>1 else F(-int(gf[0]));S=U.gen();O=F(1);zero=F(0);x=1-g;rr=4*g-be
  li=lambda z:hor(list(map(int,L.coeffs())),z);cc=lambda z:hor(list(map(int,C.coeffs())),z);aa,bb,ha,hb=map(F,(A,B,a,b));qh=lambda z:((g*bb-z)*li(g*aa)/ha+(z-g*aa)*li(g*bb)/hb)/(g*(bb-aa))
  test={'g':g,'x=mark':x-be,'qx':qh(x),'q head':li(g*aa)*li(g*bb),'q real slope':qh(O)-qh(zero),'mixed pole Gauss':prod((qh(F(j)) for j in ga),start=O),'Cx':cc(x)}
  test['only third pole']=qh(rr) if not tm else O
  failed=[nm for nm,z in test.items() if z.is_zero()]
  assert not failed
  k= (cc(rr)*qh(x)/(qh(rr)*cc(x))) if not tm else 1+2*(x-be)/g-((x-be)/g)**2
  others=2*(x-g)-be; qtail=lambda z:(z-(x-g))**2-g*g*(2-k)
  failed=[nm for nm,z in [('k0',k),('k1',k-1),('k2',k-2)] if z.is_zero()]
  assert not failed
  H=-(S**3/3-S*S-(aa+bb)*(S*S/2-S)+aa*bb*(S-1))/(-4*O/3+2*(aa+bb)-2*aa*bb)
  F4,rem=divmod(li(g*S)-H*qh(g*S),(S-aa)*(S-bb));assert rem.is_zero()
  msg['fourth grade',F4.degree()]+=dg
  assert F4.degree()==2 and F4.gcd(F4.derivative()).degree()==0;witness=int((k*(k-1)*(k-2)*F4[2]*prod(test.values(),start=O)).norm())%p;assert witness
  for sf,nn in F4.factor()[1]:
   sd=sf.degree()
   if sd==1:K=F;Q=U;lift=lambda x:x
   else:
    K=fq_default_ctx(p,dg*sd,var='e');Q=fq_default_poly_ctx(K);z1=Q(list(map(int,gf.coeffs()))).roots()[0][0];lift=lambda x:hor(list(map(int,x.to_list())),z1)
   sr=Q([lift(c) for c in sf.coeffs()]).roots();assert len(sr)==sd
   z=Q.gen();gg,xx,kk,gA,gB,t0,od=map(lift,(g,x,k,g*aa,g*bb,cc(x)*70/qh(x),others));u0=K(1)
   for s,_ in sr:
    P=z*0
    for i,j,h,t,n,d in PDEF['Star' if fr else 'Arith']:P+=K(n)/d*(v if t else 1)*gg**j*s**h*z**i
    assert not (gg*s-be).is_zero() and not P(K(be)/gg).is_zero() and P.degree()==2;msg['paid fourth/fifth vs mark',False,False]+=dg
    ss=gg*s;mat=[]
    for q in ga:
     if not tm and q==be:continue
     e=K(q);wl=K(int(W(q)));qq=lift(qh(F(q)));base=(e-gA)*(e-gB)*(e-ss)*(e-xx)*wl*(e-gg*z)
     if not tm:
      V=base*((e-(xx-gg))**2-gg*gg*(2-kk));mat.append([V,Q([qq*qq]),e*V])
     else:
      V=base*(e-od);h=qq*((K(int(L.derivative()(q)))/kk if q==be else 0)-t0*qq);mat.append([V,e*V,Q([h]),e*e*V])
    N=det(mat);nd=N.degree();assert nd==(3 if tm else 2) and P.gcd(N).degree()==0;msg['nodal',P.degree(),nd,0]+=dg
    M=[[P[2-j+i] if i<=j<=i+2 else K(0) for j in range(nd+2)] for i in range(nd)]+[[N[nd-j+i] if i<=j<=i+nd else K(0) for j in range(nd+2)] for i in range(2)]
    proof=det(M)*P[2]*N[nd]*(gg*s-be)*P(K(be)/gg);assert not proof.is_zero();witness=witness*int(proof.norm())%p
  assert witness;rows.append((gf,witness))
 print('original finite star-rear nonterminal Gauss contact',p,v,be,fr,tm,sorted(msg.items(),key=lambda x:str(x[0])),flush=True);return G/G.leading_coefficient(),rows
if __name__=='__main__':
 for p in (30119,30137):
  vv=[i for i in range(p) if 2*i*i%p==1];ga=sorted(int(x) for x,n in nmod_poly([1,-20,90,-140,70],p).roots())
  for v,b,fr,tm in product(vv,ga,(True,False),(False,True)):
   if not fr or tm:pilot(p,v,b,fr,tm,ga)
