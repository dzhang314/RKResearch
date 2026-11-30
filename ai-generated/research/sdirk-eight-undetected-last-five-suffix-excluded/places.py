from rankone import *
def atT(q,p,t0):
 w=nmod_poly([0,1],p);d=q.to_dict();assert all(not e[2] and not e[3] for e in d);return sum((int(a)*pow(t0,t,p)*w**i for (t,i,s,y),a in d.items()),nmod_poly([],p))
@lru_cache(None)
def boundary(shift):
 H=raw('star','arithmetic')[0];f=Az(H,2,Q(shift,2)-shift*rr);F=divq(f,(2*rr-1)**2);assert F.degrees()[3]==7 and Az(F,3,Q(1,2));return F
def modp(f,p):return nmod_poly([int(u.p)*pow(int(u.q),-1,p) for u in f.coeffs()],p)
def payment(fr,re,p,v,shift,h,out):
 (f,inn),(b,_),(c,_)=out;C,gua=r1(re,shift);gm=modp(C,p);assert gm.degree()==18 and gm.gcd(gm.derivative())==1 and gm.gcd(modp(gua,p))==1;P,R=divmod(f,gm**20);grade=(1008 if re=='star' else 1224);assert R.is_zero() and f.degree()==grade
 boundarycert=None;power=0
 if re=='arithmetic':
  X=nmod_poly([0,1],p);t0=shift*pow(2,-1,p)%p;B=boundary(shift);assert int(gm(t0))!=0;h0=un4(mp4(B,p,v),1);h0=h0/h0.leading_coefficient();h1=atT(h,p,t0);assert h0.degree()==7 and h1==(X-pow(2,-1,p))**2*h0;bb=atT(inn,p,t0)%h0;assert h0.gcd(bb)==1;boundarycert=(h0,bb)
  q=X-t0
  while (P%q).is_zero():P=P//q;power+=1
  assert power==(12 if fr=='star' else 8)
 theta=next(j for j in range(64) if P.gcd(b+j*c)==1);U=(b+theta*c)%P;assert U.gcd(P)==1;print('all original-calibration projections, paid scalar and true fixed-boundary unit',shift,fr,re,p,v,[d.degree() for d,i in out],'rank-one 18^20','boundary',power,'paid',P.degree(),'combination',theta,flush=True);return (P,U),boundarycert
def check(fr,re,p,v,shift=3):
 h,out=raw_hom(fr,re,p,v,shift);return payment(fr,re,p,v,shift,h,out)
if __name__=='__main__':
 for p,vs in PPL:
  for v,fr,re in itertools.product(vs,('star','arithmetic'),('star','arithmetic')):check(fr,re,p,v)
