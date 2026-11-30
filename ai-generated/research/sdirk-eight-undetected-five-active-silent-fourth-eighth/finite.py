"""Full residual fields, including every possible integrality, collision and normalized-fit guard."""
from source import *
from collections import Counter
from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
sys.path.append(str(Path(__file__).resolve().parent.parent/'sdirk-eight-silent-one-eight-reverse-live-quadratic-T-zero-l3-silent8-closed'))
from zero_local import factors,extend
def val(f,W,a,b,c):
 z=W.zero()
 for (i,j,k),v in f.to_dict().items():z+=int(v)*a**i*b**j*c**k
 return z
def leg(X):return X**4-2*X**3+9*X*X/7-2*X/7+(1+0*X)/70
def minor(K,a):
 n=len(a);D=K(1);a=[r[:] for r in a]
 for j in range(n):
  k=next((i for i in range(j,n) if not a[i][j].is_zero()),None)
  if k is None:return K(0)
  if k!=j:a[k],a[j]=a[j],a[k];D=-D
  d=a[j][j];D*=d
  for k in range(j+1,n):
   h=a[k][j]/d;a[k]=[x-h*y for x,y in zip(a[k],a[j])]
 return D
def sg(S,X,g,s,y,p,v,fr,ch,literal=None):
 F,G,d,H,md,uk,uz,RA,RT=ch;W=fq_default_poly_ctx(S);get=lambda f:val(f,W,g,s,y)[0];fa,ft=get(F),get(G)
 if literal:return literal(S,g,s,y,v,fr,(fa,ft))
 if not(fa.is_zero() and ft.is_zero()):return (fa if not fa.is_zero() else ft),'prior'
 D,hs,k2,k1,k0,ra,rt=[get(f) for f in (d,H,md,uk,uz,RA,RT)];a=S(2+2*v);b=S(2-2*v if fr=='star' else 3+4*v);m=S(0) if fr=='star' else S(1+6*v)/2;nodes=[a,b,s,y];amps=[(a-1)/2,(b-1-m)/2,hs,S(0)]
 F=W.gen();k=k2*(g*F)**2+k1*g*F+k0;L=leg(g*F);v4=[D*(F-1),D*(F**2/2-F),D*(F**3/3-F**2),D*(F**4/4-F**3)+rt*L,ra*L];M=[[a**i for a in nodes] for i in range(4)]+[amps]
 eq=sum(((-1)**j*minor(S,[r for i,r in enumerate(M) if i!=j])*v4[j] for j in range(5)),W.zero());assert k.degree()==2 and eq.degree()<=4 and k.gcd(eq).degree()==0;b=eq%k;z=k[2]**4*(b[0]**2-b[0]*b[1]*k[1]/k[2]+b[1]**2*k[0]/k[2]);assert not z.is_zero();return z,'sixth'
def run(fr,p,v,u,group,inputs=None,literal=None):
 assert (2*v*v-1)%p==0 and (u**3-4*u*u-u+2)%p==0 and (3*u**2-8*u-1)%p
 c,f,t,n,d,hs,md,uk,uz,ra,rt,hy,d1,d2,a,b=charts(fr,p,v,u) if inputs is None else inputs
 ch=(f,t,d,hs,md,uk,uz,ra,rt);cs=Counter();rec=[]
 if group=='cubic':
  H=un(hy,2);H=H/H.leading_coefficient();assert H.degree()==3 and H.gcd(H.derivative()).degree()==0;K0=fq_default_ctx(p,1);V=fq_default_poly_ctx(K0)
  for fi,i in factors(H):
   assert i==1;K,W,ip,y=extend(K0,V,V(list(map(int,fi.coeffs()))));X=W.gen();G=val(n,W,X,W.zero(),y);assert G.degree()==9 and G.gcd(G.derivative()).degree()==0;agg=1
   for z,ez in factors(G):
    assert ez==1;S,T,jp,g=extend(K,W,z);y0=jp(y);unit=jp(G[9]);Z=T.gen()
    if fr=='star':
     q=val(d2,T,g,T.zero(),y0)[0];assert not q.is_zero();s=-y0-val(d1,T,g,T.zero(),y0)[0]/q;unit*=q
    else:s=6+4*S(v)-y0
    w,tg=sg(S,Z,g,s,y0,p,v,fr,ch,literal);unit*=w;cs[tg]+=fi.degree()*z.degree();assert not unit.is_zero();agg=agg*int(unit.norm())%p
   assert agg;rec.append((fi,agg))
  assert cs==({'sixth':27} if fr=='star' else {'prior':27});out=(H,rec,None)
 else:
  h=un(a.resultant(n,2));k=un(b.resultant(n,2));full=(66,66) if fr=='star' else (171,189);assert (h.degree(),k.degree())==full
  H=h.gcd(k);assert H.degree()==(66 if fr=='star' else 117) and H.gcd(H.derivative()).degree()==0
  for fi,i in factors(H):
   assert i==1;K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,fi.coeffs()))));W=fq_default_poly_ctx(K);g=K.gen() if fi.degree()>1 else K(-int(fi[0]));Y=W.gen();eq=[val(z,W,g,W.zero(),Y) for z in (a,b,n)];fc=next((x.leading_coefficient() for x,z in zip(eq,(a,b,n)) if x.degree()==z.degrees()[2]),None);assert fc is not None;yd=eq[0].gcd(eq[1]).gcd(eq[2]);assert yd.degree()==1;agg=1
   for fy,ey in factors(yd):
    assert ey==1;U,V,jp,y=extend(K,W,fy);g0=jp(g);X=V.gen();cs0=[val(z,V,g0,X,y) for z in (c,f,t)];unit=jp(fc)
    if fr=='star':ss=[(X-(2*y+1)/3,1)]
    else:
     sl=next((z.leading_coefficient() for z,h0 in zip(cs0,(c,f,t)) if z.degree()==h0.degrees()[1]),None);assert sl is not None;unit*=sl;gg=cs0[0].gcd(cs0[1]).gcd(cs0[2]);assert gg.degree()==1;ss=factors(gg)
    for fs,es in ss:
     assert es==1;S,T,sp,s=extend(U,V,fs);g1,y1=sp(g0),sp(y);w,tg=sg(S,T.gen(),g1,s,y1,p,v,fr,ch,literal);wt=sp(unit)*w;assert not wt.is_zero();agg=agg*int(wt.norm())%p;cs[tg]+=fi.degree()*fy.degree()*fs.degree()
   assert agg;rec.append((fi,agg))
  assert cs=={'sixth':H.degree()};q0,r0=divmod(h,H);q1,r1=divmod(k,H);assert r0.is_zero() and r1.is_zero() and q0.gcd(q1)==1
  out=(H,rec,(q0,q1) if fr=='arithmetic' else None)
 print('original fifth/terminal field and actual sixth test',fr,group,p,v,u,'support',out[0].degree(),'outcome',sorted(cs.items()),flush=True);return out
