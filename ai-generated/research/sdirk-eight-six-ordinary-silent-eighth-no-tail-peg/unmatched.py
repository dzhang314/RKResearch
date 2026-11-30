"""Two unmarked tail pegs. Four-site signed shape, whole original ordered norm and true fifth tests."""
from pathlib import Path
import sys,itertools
r=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(r/'sdirk-eight-six-ordinary-silent-eighth-both-tail-pegs'))
from overlap import *
def msm(pe,U,n):
 co=[iY]
 for e in pe:co=[rd(-e*co[0])]+[rd(co[i-1]-e*co[i]) for i in range(1,len(co))]+[co[-1]]
 return [rd(sum(a*U**i/(1+j+i) for i,a in enumerate(co))) for j in range(n)]
@lru_cache(None)
def src0(fr):
 ch,o=geometry(fr);q=ch[4];A,B=o[:2];pe=[A,B,rr-uu,rr];U=1+rr;M0,M1,M2,M3=msm(pe,U,4);De=rd(M0*M2-M1*M1);E=rd(M1*M2-M0*M3);F=rd(M1*M3-M2*M2);c=rd(-U*E);n=rd(U**2*F)
 qj={(i,j):rd(sum(cz(cz(cz(q,2,k),4,i),5,j)*U**(4-k) for k in range(5))) for i in range(3) for j in range(3)};Q0=lambda i,j:qj[i,j]
 a=rd(De*(Q0(1,0)-Q0(0,1))+c*(Q0(2,0)-Q0(0,2))+n*(Q0(2,1)-Q0(1,2)))
 b=rd(De**2*Q0(0,0)+De*c*Q0(0,1)-De*n*(Q0(2,0)+Q0(0,2))+c*c*Q0(0,2)+De*n*Q0(1,1)+n*c*Q0(1,2)+n*n*Q0(2,2))
 P=rd(b*b+c*a*b+De*n*a*a)
 S=ss;check=rd(sum(qj[i,j]*S**i*(c-De*S)**j*De**(2-j) for i in range(3) for j in range(3))-De*a*S-b);shape=rd(De*S*S-c*S+n)
 while check and check.degrees()[4]>=2:
  e=check.degrees()[4];check=rd(De*check-cz(check,4,e)*S**(e-2)*shape)
 assert not check and [z.degrees()[3] for z in (De,E,F)]==[8,8,8];assert P.degrees()[3]==(44 if fr=='star' else 46);assert rd(ch[4]*o[6])==rd(ch[2]*ch[1]-ch[3]*ch[0]) and gcds(o[7],o[8])==1
 print('original 4-mask pivot and both compatibility minors',fr,8,8,8,'full ordered raw fifth norm',P.degrees()[3],flush=True)
 return P,De,E,F,c,n,a,b,pe,ch,o
def obs(fr,p,v,u,S,Z,g,s,y,anchors):
 ch,o=src0(fr)[-2:];get=lambda z:val(mod(z,p,v,u),Z,g,s,y)[0];A,B,_,_=anchors;ea,et,pa,pt=map(get,ch[:4]);d=get(o[6]);E3=(y-A)*(y-B)*(y-s);assert get(ch[4]).is_zero() and not d.is_zero() and not(ea.is_zero() and et.is_zero());piv=ea if not ea.is_zero() else et
 h5=H4(y,A,B)-E3*(pa/ea if not ea.is_zero() else pt/et);of=h5-H4(y,A,B);assert (ea*of+E3*pa).is_zero() and (et*of+E3*pt).is_zero();m=S(0) if fr=='star' else S(1+6*v)/2;hs=[(A-1)/2,(B-1-m)/2,H4(s,A,B),h5];ps=[A,B,s,y,*anchors[2:]];Y=Z.gen();D=Z.one()
 for a in ps:D*=Y-g*a
 assert I(D).is_zero() and I(Y*D).is_zero();vals=[hs[i]*I(D//(Y-g*ps[i])) for i in range(4)];out=d*piv
 for x,z in itertools.combinations(vals,2):out*=x-z
 assert not out.is_zero();return out
def run(fr,p,v,u,raw=None,check=None):
 assert (2*v*v-1)%p==0 and (4*v)%p and (u**3-4*u*u-u+2)%p==0 and (3*u*u-8*u-1)%p
 P,De,E,FF,c,n,a,b,pe,ch,o=src0(fr);Q,De,E,FF,c,n,a,b,*pp=map(lambda z:modrr(z,p,v,u),(P,De,E,FF,c,n,a,b,*pe));assert De.degree()==E.degree()==FF.degree()==8 and De.gcd(E)==1;assert Q.degree()==P.degrees()[3]
 if raw is not None:assert raw==Q
 Q=Q/Q.leading_coefficient();reps=Q.gcd(Q.derivative());base=Q//reps;assert base.degree()==(31 if fr=='star' else 46) and base.gcd(base.derivative())==1 and Q%base==0 and base**2%Q==0
 K=fq_default_ctx(p,1);V=fq_default_poly_ctx(K);rec=[];nn=0
 for ft,ex in factors(base):
  assert ex==1;F,W,ip,th=extend(K,V,V(list(map(int,ft.coeffs()))));X=W.gen();ev=lambda f:W(list(map(int,f.coeffs())))(th);D,cc,ne,aa,bb=map(ev,(De,c,n,a,b));ps=list(map(ev,pp));assert not D.is_zero() and not (1+th).is_zero();g=1/(1+th);shape=D*X**2-cc*X+ne;lin=D*aa*X+bb;G=shape.gcd(lin);assert G.degree() in (1,2);wt=int((D*(1+th)).norm())%p
  for fs,es in factors(G):
   assert es==1;S,Z,jp,s=extend(F,W,fs);y=jp(cc/D)-s;g0=jp(g);js=list(map(jp,ps));vv=[s,y,*js];gd=S(1)
   for h,k in itertools.combinations(vv,2):gd*=h-k
   assert not gd.is_zero();gt=gd*obs(fr,p,v,u,S,Z,g0,s,y,js);wt=wt*int(gt.norm())%p;nn+=ft.degree()*fs.degree()
  if check is not None:ct=check(fr,p,v,u,F,W,th);assert ct==G.degree()
  assert wt;rec.append((ft,wt))
 assert nn==Q.degree();print('whole four-anchor/fifth norm; retained diagonal and ordered actual fourth cases',fr,p,v,u,Q.degree(),base.degree(),nn,'all six early pair comparisons fail',flush=True);return base,rec,(De,E)
