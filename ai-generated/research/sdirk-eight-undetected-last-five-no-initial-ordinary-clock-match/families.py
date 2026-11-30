from seal import *
from importlib.util import spec_from_file_location,module_from_spec
qpath=ROOT0.parent/'sdirk-eight-undetected-last-five-head-pegs-not-both-ordinary/head.py';spc=spec_from_file_location('original_two_fixed_heads',qpath);hb=module_from_spec(spc);spc.loader.exec_module(hb)
H2=hb.Head()
def scalar(a,p,v):return atgamma(a,p,v,1)
@lru_cache(None)
def terminalmodel(fr,re,which,at):
 A,B=geometry(fr)[1][:2];e=A if which==2 else B;g=gg if at<10 else invc(rd(1+e));t=1-g
 if at==10:w=rd(g*gg)
 elif at==9:w=rd(t-g*e)
 else:w=rd(2*g-(t-g*e) if re=='star' else (t-g*e)/2)
 d=rd(2*g-w if re=='star' else 2*w);pe=[rd(t-d),rd(t-w),rd(t)];x=rr;N=rd((x-pe[0])*(x-pe[1])*(x-pe[2]));M=[rd(sum(cz(N,3,i)/(i+j+1) for i in range(4))) for j in range(5)];a,b,c,d0,f=M;D=rd(a*c-b*b);n1=rd(b*c-a*d0);n0=rd(b*d0-c*c);H=rd(D*f+n1*d0+n0*c);kin=rd(g*g+2*g*w-w*w);assert H;guards=[rd(g),w,d,rd(w-d),kin,D];gone=[]
 for nm,guard in zip(('gamma','w','d','w-d','k-num','pivot'),guards):
  if not guard:return None
  while True:
   y=H2.gcd(H,guard,2)
   if y.degrees()[2]==0:break
   gone.append((nm,y.degrees()[2]));H=divide(H,y)
 # physical grade accepted from actual original polynomial, not individual residue.
 print('true single fixed terminal',fr,re,which,at,'original free coordinate degree',H.degrees()[2],'paid guard factors',gone,flush=True);return H,(g,w,pe,D,n1,n0)
def fixed(fr,re,p,v,which,at,control=None,ordering=None):
 tix=(2+2*v if which==2 else (2-2*v if fr=='star' else 3+4*v))%p;HH=atgamma(projections(re),p,v,tix);assert HH.degree()==(15 if re=='star' else 30) and HH.gcd(HH.derivative())==1;K=physK();cnt=0;rec=[]
 for ft,j in HH.factor()[1]:
  assert j==1;E=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,ft.coeffs()))));W=fq_default_poly_ctx(E);x=W.gen();o=E(0);g=E.gen() if ft.degree()>1 else E(-int(ft[0]));t=1-g;K0=ev(K,[o,o,g,x,o,E(tix)],W.zero(),p);assert K0.degree()==3;lead=K0.leading_coefficient();K0=K0/lead;q=K0(t-x).gcd(K0(t-2*g+x) if re=='star' else K0(t-2*x));assert q.degree()==(2 if re=='star' else 1) and q.gcd(q.derivative()).degree()==0;wt=int((g*lead).norm())%p
  for fu,eu in factors(q):
   F,Y,jp,w=extend(E,W,fu);t0=jp(t);g0=jp(g);d=2*g0-w if re=='star' else 2*w;k=1+2*w/g0-(w/g0)**2;other=(-jp(K0[2])-(t0-w)-(t0-d))/g0;z,Z=(F(tix),other) if at==6 else (other,F(tix));pe=[z,Z,(t0-d)/g0,(t0-w)/g0,t0/g0];assert all(i!=j for i,j in itertools.combinations(pe,2))
   if ordering is not None:ordering(F,Y,fr,re,p,v,which,at,g0,pe,k)
   unit=seals(F,Y,p,v,fr,re,g0,pe,k,control);assert eu==1;wt=wt*int(unit.norm())%p;cnt+=ft.degree()*fu.degree()
  assert wt;rec.append((ft,wt))
 assert cnt==30;print('fixed initial silent peg at nonterminal ordinary stage; separate degree-seven twist and terminal units',fr,re,p,v,which,at,HH.degree(),cnt,flush=True);return HH/HH.leading_coefficient(),rec
def runterm(fr,re,p,v,which,at,control=None,ordering=None):
 ret=terminalmodel(fr,re,which,at);cnt=0;rec=[]
 assert ret is not None
 H,(gg0,ww,pee,dd,nn,mm)=ret;hh=scalar(H,p,v);assert hh.degree()==H.degrees()[2] and hh.gcd(hh.derivative())==1
 for ft,exp in hh.factor()[1]:
  assert exp==1;E=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,ft.coeffs()))));W=fq_default_poly_ctx(E);x=W.gen();o=E(0);c=E.gen() if ft.degree()>1 else E(-int(ft[0]));get=lambda q:sum((int(a)*c**i for i,a in enumerate(scalar(q,p,v).coeffs())),o);g,w,D,b,a=map(get,(gg0,ww,dd,nn,mm));pe=list(map(get,pee));assert not g.is_zero() and not D.is_zero();k=1+2*w/g-(w/g)**2
  assert not k.is_zero();wt=int((D*g*k).norm())%p
  q=x*x+b/D*x+a/D;assert q.gcd(q.derivative())==1 and all(not q(e).is_zero() for e in pe)
  for fy,ey in factors(q):
   F,Y,jp,z=extend(E,W,fy);g1=jp(g);Z=-jp(b/D)-z;pp=[z/g1,Z/g1]+[jp(e)/g1 for e in pe]
   if ordering is not None:ordering(F,Y,fr,re,p,v,which,at,g1,pp,jp(k))
   unit=seals(F,Y,p,v,fr,re,g1,pp,jp(k),control);assert ey==1;wt=wt*int(unit.norm())%p;cnt+=ft.degree()*fy.degree()
  assert wt;rec.append((ft,wt))
 assert cnt==2*hh.degree();print('fixed initial silent peg at terminal ordinary stage; separate degree-seven twist and terminal units',fr,re,p,v,which,at,hh.degree(),cnt,flush=True);return hh/hh.leading_coefficient(),rec

def run(fr,re,p,v,which,at,control=None,ordering=None):return (fixed if at<8 else runterm)(fr,re,p,v,which,at,control,ordering)
