from original import *
from grade5 import grade5
from flint import fmpz_mod_poly_ctx
from collections import Counter
def ev(mp,xs,o,p):
 d=mp.to_dict();ce={};ret=o
 for ii,k in d.items():
  term=int(k.p)*pow(int(k.q),-1,p) if hasattr(k,"q") else int(k)
  for j,e in enumerate(ii):
   if e:
    a=(j,e)
    if a not in ce:ce[a]=xs[j]**e
    term=term*ce[a]
  ret+=term
 return ret

def finite(fr,re,p,v,independent=None,hardware=None):
 ch,HM,AA,BB,cap=prepare(fr,re,p,v);C,FD,TD=ch[:3];KP=physK()
 if hardware is not None:hardware(fr,re,p,v,ch,HM,AA,BB)
 F,G=[O.un(s.resultant(HM,2)) for s in (AA,BB)];assert [F.degree(),G.degree()]==cap;h=F.gcd(G);assert h.gcd(h.derivative())==1 and h.degree()=={('star','star'):114,('star','arithmetic'):228,('arithmetic','star'):207,('arithmetic','arithmetic'):414}[fr,re];rec=[]
 for ft,e in h.factor()[1]:
  assert e==1
  E=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,ft.coeffs()))));Y=fq_default_poly_ctx(E);x=Y.gen();o=E(0);g=E.gen() if ft.degree()>1 else E(-int(ft[0]));qq=[ev(m,(g,o,x),Y.zero(),p) for m in (AA,BB,HM)];assert any(f.degree()==m.degrees()[2] for f,m in zip(qq,(AA,BB,HM)));gy=qq[0].gcd(qq[1]).gcd(qq[2]);assert gy.degree()==1 and not g.is_zero();y=-gy[0]/gy[1]
  sc=[ev(z,(g,x,y),Y.zero(),p) for z in (C,FD,TD)];gc=sc[0].gcd(sc[1]).gcd(sc[2]);assert any(f.degree()==m.degrees()[1] for f,m in zip(sc,(C,FD,TD))) and gc.degree()==1;s=-gc[0]/gc[1];assert fr!='star' or s==(2*y+1)/3
  from uncal import head
  a,b=E(2+2*v),E(2-2*v if fr=='star' else 3+4*v);m=o if fr=='star' else E(1+6*v)/2;ha,hb=(a-1)/2,(b-1-m)/2
  def rr(x,h):
   M=L.ord3(x,h);return M[2]-(a+b)*M[1]+a*b*M[0]
  hs=-rr(s,o)/(rr(o,E(1))-rr(o,o));nd=[a,b,s,y];hs0=[ha,hb,hs,o];assert not hs.is_zero() and all(not (u-v).is_zero() for u,v in itertools.combinations(nd,2))
  L4,ell,la,lt=head(E,Y,fr,v,g,nd,hs0,o,o);piv=L4(s)-ell(s)*hs;assert not piv.is_zero();rA,rT=L.literal(E,x,[a,b],[ha,hb],s,hs);alA=(rA-la(s)*hs)/piv;alT=(rT-lt(s)*hs)/piv;AA5,TT=L.literal(E,x,nd[:3],hs0[:3],y,o);assert AA5==alA*L4(y) and TT==alT*L4(y)
  orig=[o,o,g,x,o,y];k=ev(KP,orig,Y.zero(),p);lc=k.leading_coefficient();assert not lc.is_zero();k=k/lc;assert k.degree()==3 and k.gcd(k.derivative()).degree()==0;tail=1-g;assert not k(g*y).is_zero() and not k(tail).is_zero()
  if re=='star':z=-k[2]-2*(tail-g)
  else:
   ru=k(tail-x).gcd(k(tail-2*x));assert ru.degree()==1;U=-ru[0]/ru[1];z=-k[2]-(tail-U)-(tail-2*U)
  assert k(z).is_zero();z/=g;MS=L.ord3(z,o);MM=[[ee**i for ee in nd]+[MS[i]] for i in range(3)]+[hs0+[alA*L4(z)],[ee**3 for ee in nd]+[z**4/4-z**3+alT*L4(z)]];det=L.det(E,MM);assert not det.is_zero()

  sl=next(f.leading_coefficient() for f,m in zip(qq,(AA,BB,HM)) if f.degree()==m.degrees()[2]);ss=next(f.leading_coefficient() for f,m in zip(sc,(C,FD,TD)) if f.degree()==m.degrees()[1]);headg=L.prod(E(1),[e-t for e,t in itertools.combinations(nd,2)]);assert not headg.is_zero() and not L4(y).is_zero()
  if independent is not None:independent['node'](E,Y,fr,re,p,v,g,y,z);gate=independent['stage']
  else:gate=None
  sev=grade5(E,Y,fr,p,v,g,nd,hs0,z,alA,alT,control=gate);wt=g*sl*ss*lc*det*sev*piv*headg*ha*hb*hs*L4(y)*k(g*y)*k(tail);assert not wt.is_zero();rec.append((ft,int(wt.norm())%p))
 a,ra=divmod(F,h);b,rb=divmod(G,h);assert ra.is_zero() and rb.is_zero() and a.gcd(b)==1;print('original noncubic fifth, full grades, all common residues and genuine sixth/seventh',fr,re,p,v,cap,h.degree(),flush=True);return h,rec,((a,b) if fr=='arithmetic' else None)
