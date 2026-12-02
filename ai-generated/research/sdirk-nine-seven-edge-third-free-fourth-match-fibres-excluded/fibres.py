"""Original split/Gram elimination after certified simultaneous reduction. No pivot on the unknown split."""
from pathlib import Path
import json,sys
from flint import nmod_poly as P,fmpz_mod_poly_ctx as PC,fq_default_ctx as FC
from itertools import combinations
from math import comb,factorial
from hashlib import sha256
pre=Path(__file__).resolve().parent.parent/'sdirk-nine-seven-edge-third-free-fourth-match-cover'
sys.path.insert(0,str(pre));from pencil import ca
def mul(a,b):return [sum(a[i]*b[k-i]for i in range(max(0,k+1-len(b)),min(k+1,len(a))))for k in range(len(a)+len(b)-1)]
def ev(f,x):
 y=0
 for a in reversed(f):y=y*x+a
 return y
def fac(lst):
 a=[1]
 for y in lst:a=mul(a,[-y,1])
 return a
def det(A):
 if len(A)==1:return A[0][0]
 return sum((-1)**i*x*det([a[:i]+a[i+1:]for a in A[1:]])for i,x in enumerate(A[0]))
def element(F,p,z,qp,case,tau,raw):
 zero,one=F(0),F(1);q=F(qp);u=F(min(int(a)for a,e in P([-1,-2,1],p).roots()));I=7*q;T=I+2
 mm=[[sum((F(comb(n,i)*comb(j,k)*(-1)**(n-i+j-k)*factorial(k))/factorial(i+k+1)*T**(i+k)for i in range(n+1)for k in range(j+1)),zero)for j in range(9-n)]for n in range(8)]
 mu=lambda k,a:sum((v*w for v,w in zip(mm[k],a)),zero)
 L=lambda n:[sum((F(comb(n,j)*comb(j,k)*(-1)**(n-j))/factorial(j)for j in range(k,n+1)),zero)for k in range(n+1)]
 L3,L4=L(3),L(4);_,meta=ca(q,u,z,F,lambda a:one/a,case);assert all(g!=0 for g in meta['gg'])
 D,Y=meta['dy'];S=[tau,-Y,D];s=meta['ns']/meta['ds'];ls=meta['ys'];h=ls[case];c=ls[4];nom=4*q;la=mm[7][0];U=fac(ls[:4]);sc=meta['sc'];Fc=meta['Fc_num']/sc;L3c=mul([-c,one],L3);n0,n1=mu(3,L3c),mu(3,[zero]+L3c);rho=mu(2,mul(S,L4))/la;theta=(mu(2,mul(S,L3c))-rho*n0)/(n1-nom*n0);B=[rho-nom*theta,theta];psi=lambda f:mu(2,mul(S,f))-mu(3,mul(B,f));deltac=psi(L3)/Fc;delta=[]
 for i in range(4):
  k=fac(ls[:i]+ls[i+1:4]);delta.append((psi(k)-deltac*ev(k,c))/ev(k,ls[i]))
 delta+=[deltac,zero];ls=ls+[s];mass=[]
 for i,o in enumerate(ls):
  f=fac(ls[:i]+ls[i+1:]);mass.append(mu(3,f)/ev(f,o))
 nu=lambda a,b:mu(3,mul(fac([a,b]),L3));Fold=Fc if case==4 else zero
 pooledF=nu(c,s)/((h-c)*(h-s))if case!=4 else (mu(3,[zero]+L3)-s*mu(3,L3))/(c-s)
 kap=pooledF-Fold*mass[case];fs=[zero,zero,zero,zero,Fc,nu(c,h)/((s-c)*(s-h)*mass[-1])]
 hs=[];rows=[];v=[zero]*6
 for j,o in enumerate(ls):
  w=mass[j];d=delta[j];b=ev(B,o);sp=ev(S,o);assert sp!=0
  W=b*w+d;ff=fs[j];P1=(b*pooledF+Fold*d if j==case else ff*W);P2=(2*Fold*P1-Fold**2*W if j==case else ff**2*W)
  contributions=[W,o*W,o**2*W,P1,o*P1,P2];v=[a+vv/sp for a,vv in zip(v,contributions)]
  if j==case:continue
  l=I-o;L2=ev(L(2),l);G=ff-ev(L3,o);Z=(2*l-(l-4)*L2)*W+3*L2*sp*w;rows.append([Z,l*Z,4*l*W*G,((l-4)*W-3*sp*w)*G])
 m0,m1,m2,k0,k1,Q=[r-a for r,a in zip(mm[2][:3]+[mu(2,L3),mu(2,[zero]+L3),mu(2,mul(L3,L3))],v)]
 hdet=m0*m2-m1*m1;b=ev(B,h);sp=ev(S,h);G0=hdet*Q-m2*k0**2+2*m1*k0*k1-m0*k1**2;G1=-hdet*b*kap**2/sp
 l=I-h;L2=ev(L(2),l);g=Fold-ev(L3,h);za=(2*l-(l-4)*L2)*b+3*L2*sp;x0=4*l*b;x1=(l-4)*b-3*sp
 r0=[za,l*za,g*x0,g*x1];r1=[zero,zero,kap*x0,kap*x1]
 assert all(det([rows[i]for i in ix])==0 for ix in combinations(range(5),4))
 for ix in combinations(range(5),3):
  d0=det([rows[i]for i in ix]+[r0]);d1=det([rows[i]for i in ix]+[r1]);res=d1*G0-d0*G1
  if res!=0:return list(ix),list(map(int,res.polynomial()))
 raise AssertionError('retained a genuine split/square residue')
def run(emit=False):
 fixed=json.loads((pre/'fibre-data.json').read_text());archive={}
 for ps,val in sorted(fixed.items(),key=lambda kv:int(kv[0])):
  p=int(ps);q=val['q'];out=[]
  for c,tab in enumerate(val['cases']):
   fs=[]
   for part in tab['parts']:
    f=part['f'];F=FC(modulus=PC(p)(f),fq_type='FQ_NMOD');z=F(list(map(int,P([0,1],p)%P(f,p))));tau=F(part['tau']);ix,a=element(F,p,z,q,c,tau,tab['raw']);mod=P(f,p);A=P(a,p);G,J,H=A.xgcd(mod);assert G.is_one()and A*J+mod*H==G
    fs.append(dict(f=f,tau=part['tau'],ix=ix,unit=a,inv=list(map(int,J))))
   print('two genuine split/Gram linear equations incompatible; complete place',p,'match',c,'all component degrees',[len(j['f'])-1 for j in fs], 'unit receipts',len(fs));out.append(fs)
  archive[ps]=out
 s=json.dumps(archive,sort_keys=True,separators=(',',':'))+'\n';f=Path(__file__).resolve().with_name('square-data.json')
 if emit:f.write_text(s)
 else:assert f.read_text()==s
 print('independent complete residue placements, 250 algebraic degrees each; exact square unit archive',sha256(s.encode()).hexdigest())
if __name__=='__main__':run('--emit'in sys.argv)
