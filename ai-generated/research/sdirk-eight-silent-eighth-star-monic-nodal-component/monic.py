"""Monic ordinary D8 physical cut and proof that the degree-(9,3) clock component is empty."""
from pathlib import Path
import sys
sys.dont_write_bytecode=True
home=Path(__file__).resolve().parent
sys.path.insert(0,str(home.parent/'sdirk-eight-silent-eighth-entire-star-finite'))
from finite import *
sys.path.insert(0,str(home.parent/'sdirk-eight-silent-eighth-star-both-terminal-fifth-pivots'))
from pivots import cubic
from factor import small
def qdiv(F,H):
 # Division in (g,s) over the reduced coefficient number field.
 k,m=max((a[2],a[4]) for a in H.to_dict())
 assert coeff(coeff(H,2,k),4,m)==1
 Q0=zero
 while F:
  kk,mm=max((e[2],e[4]) for e in F.to_dict())
  assert kk>=k and mm>=m
  v=coeff(coeff(F,2,kk),4,mm)*g**(kk-k)*s**(mm-m);Q0+=v;F=red(F-v*H)
 return Q0
def monic():
 R,guards,(A,B,H,x,q,c),D,E,P=cal();y=(3*s-1)/2
 yy=(3*ss-1)/2
 _,(AA,BB,_,ha0,hb0,H0,_,_,_,*other)=geometry('star')
 Ea,_,Pa,*_=geometry('star')[0]
 M=shrink(rd(4*Az(Ea,5,yy)*Az(H0,4,yy)-4*(yy-AA)*(yy-BB)*(yy-ss)*Az(Pa,5,yy)))
 ha,hb=shrink(ha0),shrink(hb0);v0=(A,B,s,y);sites=[g*q0 for q0 in v0]
 def K3(x,e):
  e1,x1=e-Q(1,2),x-Q(1,2);e2,x2=e*e-e+Q(1,6),x*x-x+Q(1,6)
  return red(1+12*x1*e1+180*x2*e2+2800*ev(L3,x)*ev(L3,e))
 f0=[]
 for i in range(4):
  others=[v for h,v in enumerate(v0) if i!=h];v=red((-1)**(3-i)*reduce_red(others[k]-others[h] for h,k in combinations(range(3),2)))
  den=[red(H**2*M**2*inv_constant(ha)**2),red(H**2*M**2*inv_constant(hb)**2),M**2,red(H**2*E**2)][i]
  f0.append(red(v*den*red(ev(L4,x)*K3(c,sites[i])-ev(L4,c)*K3(x,sites[i]))))
 W=[sum((red(h*S0) for h,S0 in zip(f0,vals)),zero) for vals in ([red(v*ev(L4,v)) for v in sites],[-ev(L4,v) for v in sites],[ev(L3,v) for v in sites])]
 return W
def modP(F,p,tt,uu):
 K=nmod_mpoly_ctx.get(('g','s','z'),p);d={}
 for (i,j,g,z,s),a in F.to_dict().items():
  assert int(a.q)%p
  key=g,s,z;d[key]=(d.get(key,0)+int(a.p)*pow(int(a.q),-1,p)*pow(tt,i,p)*pow(uu,j,p))%p
 return K.from_dict(d)
def uni(P,p):
 return nmod_poly([P.to_dict().get((i,0,0),0) for i in range(P.degrees()[0]+1)],p)
def verify():
 N,J,*_=full();Dsmall=C.from_dict({(0,j,k,0,l):Q(a,b) for j,k,l,a,b in small});Bbig=qdiv(N,Dsmall);assert red(Dsmall*Bbig)==N and Dsmall.degrees()[2:]==(9,0,3) and Bbig.degrees()[2:]==(22,0,12)
 H=cubic(Dsmall,J);assert H.degrees()[2]==321
 G,s0=rankzero()[0];gf=lft(G);sv=lft(s0)
 K,rem=divmod(H,g**10*gf**3);assert not rem and K.degrees()[2]==275 and red(K*g**10*gf**3)==H
 print('Exact small/large split verified; small projection is gamma^10*G0^3*K275 (degree 321)')
 U=at(Dsmall,4,sv);print('A(s0) mod G0 zero?',not red(U%gf),flush=True);assert not red(U%gf)
 co,rem=divmod(Dsmall-U,s-sv);assert not rem;co=red(co%gf);assert co.degrees()[4]==2 and not red((Dsmall-(s-sv)*co)%gf)
 M=cal()[0];W6=monic();A0=mat_minor(M[0],M[4],W6);V0=mat_minor(M[3],M[4],W6)
 # All later characteristic-zero determinants are fixed-size; check their exact source degrees and
 # bound the s degree of Res_z(A0,V0) by 2*deg_s(A0)+deg_s(V0). Any drop is padded below.
 assert A0.degrees()[2:]==(38,1,38) and V0.degrees()[2:]==(49,2,46)
 T3,T4=mat_minor(M[0],M[1],M[2]),mat_minor(M[0],M[1],M[3])
 assert T3.degrees()[2:]==(30,3,23) and T4.degrees()[2:]==(29,4,23)
 print('raw monic minors (g,s,z)=(38,38,1),(49,46,2); no source deflations')
 for p,t0,u0 in [(1129,203,238),(1783,79,191)]:
  m=lambda v:modP(v,p,t0,u0)
  A,V,small0,J0=[m(v) for v in (A0,V0,Dsmall,J)]
  assert A.degrees()[2]==1 and V.degrees()[2]==2 and small0.degrees()[1]==3 and J0.degrees()[1]==21
  Qz=A.resultant(V,2);d=Qz.degrees()[1];P0=uni(small0.resultant(Qz,1),p)
  # Pad to the fixed s bound by the known nonzero leading term of the first input.
  # This convention works whether or not the top s terms cancel already in characteristic zero.
  bound=2*38+46
  def fc(v):return uni(v.context().from_dict({(i,0,0):w for (i,j,z),w in v.to_dict().items() if j==v.degrees()[1]}),p)
  P0*=fc(small0)**(bound-d)
  f=uni(m(K),p);G0=uni(m(gf),p)
  assert f.degree()==275 and G0.degree()==12 and uni(small0.resultant(J0,1),p)==uni(m(H),p)
  big0=m(Bbig);assert big0.degrees()[1]==12
  bp=uni(big0.resultant(J0,1),p);assert bp.degree()==22*21+12*44==990
  br=uni(big0.resultant(Qz,1),p)*fc(big0)**(bound-d)
  gg=bp.gcd(br);print('remaining component: full primary degree',bp.degree(),'companion padded',br.degree(),'pair-count upper',gg.degree(),flush=True)
  extra=m(T3).resultant(m(T4),2);assert m(T3).degrees()[2]==3 and m(T4).degrees()[2]==4
  ccx=uni(big0.resultant(extra,1),p)*fc(big0)**(7*23-extra.degrees()[1])
  fin=gg.gcd(ccx);bc=bp//fin
  assert bp==bc*fin and br%fin==0 and ccx%fin==0 and bc.gcd(br//fin).gcd(ccx//fin)==1
  print('with the raw original terminal (3,4)-minor companion joint degree',fin.degree(),flush=True)
  assert fin.gcd(G0)==1
  print('full degree-twelve exceptional diagonal has no overlap with the joint large-component projection',flush=True)
  cc=m(co);assert cc.degrees()[1]==2
  T0=uni(cc.resultant(J0,1),p)
  # Exceptional residual: source integral coefficient degrees 2 and 21 retained; no new unknown unit.
  for tag,a,b in [('regular',f,P0%f),('G0 exceptional',G0,T0%G0)]:
   h,U,V=a.xgcd(b)
   print(tag,p,'degree',a.degree(),b.degree(),'gcd',h.degree(),flush=True)
   assert h==1 and U*a+V*b==1
   seq=[[int(x) for x in pp.coeffs()] for pp in (a,b,U,V)];dig=sha256((';'.join(','.join(map(str,z)) for z in seq)).encode()).hexdigest()
   print('regularity',p,t0,u0,tag,'LC',int(a.leading_coefficient()),int(b.leading_coefficient()),'digest',dig,flush=True)
   if p==1129 and args.vectors:print('VECTOR',residues(seq,p))
 return Bbig
if __name__=='__main__':verify()
