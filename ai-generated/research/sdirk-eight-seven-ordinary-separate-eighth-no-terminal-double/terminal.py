"""Original singleton cardinal rows, Hilbert-kernel pencil, and paid star specialization."""
import itertools,sys
from pathlib import Path
root=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(root/'sdirk-eight-seven-ordinary-separate-eighth-one-terminal-match'))
from kernel import *
from flint import fmpq_poly
def det3(M):
 return rd(sum((-1)**sum(u[i]>u[j] for i,j in ((0,1),(0,2),(1,2)))*mul(*(M[i][u[i]] for i in range(3))) for u in itertools.permutations(range(3))))
def exactmon(a,b,idx):
 z=qmon(a,b,idx);assert rd(z*b)==a;return z
@lru_cache(None)
def shapes(fr,i):
 assert i in (4,5);ch,o=geometry(fr);A,B,m,ha,hb,H=o[:6];assert rd(ch[4]*o[6])==rd(ch[2]*ch[1]-ch[3]*ch[0]) and gcds(o[7],o[8])==1
 U=1+rr;s,y=ss,yy;pe=[A,B,s,y,rr-uu,rr];gap=B-A;q=ti(ch[4],U,s,y)
 ms=msm(pe,U,2);ns=[msm([e for k,e in enumerate(pe) if k!=j],U,2) for j in range(3)];ww=[rd(mul(ms[0],w[1])-mul(ms[1],w[0])) for w in ns]
 vp=[rd(mul(B-x,ha,ww[0])+mul(x-A,hb,ww[1])) for x in pe[:3]]
 le=[leg(z,U) for z in pe];lv=[w[-1] for w in le];kv=[rd(sum(mul(c,U**(6-2*j),w[j],le[i][j]) for j,c in enumerate((1,12,180,2800)))) for w in le];J=rd(lv[0]*kv[1]-lv[1]*kv[0]);b0=rd(mul(ha,vp[0],kv[1])-mul(hb,vp[1],kv[0]));b1=rd(mul(lv[0],hb,vp[1])-mul(lv[1],ha,vp[0]))
 f0=rd(mul(gap,H,ww[2])-vp[2]);g0=rd(mul(J,H,vp[2])-mul(b0,lv[2])-mul(b1,kv[2]));E=rd((s-A)*(s-B));E3=rd((y-A)*(y-B)*(y-s))
 F,G=[exactmon(exactmon(z,E,4),U,3) for z in (f0,g0)]
 ea=ti(ch[0],U,s,y);pa=ti(ch[2],U,s,y);n5=rd(mul(ea,Az(H,4,y))-mul(E3,pa));ia,ib=invc(ha),invc(hb)
 def row(j,z):
  den,num=(iY,H) if j==2 else (ea,n5);x=pe[j];lin=rd(mul(B-x,ia,z[0])+mul(x-A,ib,z[1]));return rd(mul(gap,den,z[j])-mul(num,lin))
 a,b=[row(2,z) for z in (lv,kv)];c,d=[row(3,z) for z in (lv,kv)];K=exactmon(exactmon(rd(mul(a,d)-mul(b,c)),E3,5),E,4)
 assert [z.degrees()[3:] for z in (q,F,G,K)]==[(4,2,2),(10,1,2),(19,4,2),(13,4,2)];print('original physical quintet; paid (s-A)(s-B)U twice and (s-A)(s-B)(y-A)(y-B)(y-s) once',fr,i+5,'quadratic parents',(4,2),(10,1),(19,4),(13,4),flush=True)
 return q,F,G,K
@lru_cache(None)
def arithmetic(i):
 q,F,G,K=shapes('arithmetic',i);U=1+rr;D=exactmon(det3([[cz(z,5,j) for j in range(3)] for z in (q,F,G)]),U**2,3);R=rd(q.resultant(F,5));Z=rd(q.resultant(K,5));assert [x.degrees()[3:5] for x in (D,R,Z)]==[(29,7),(28,6),(34,11)]
 # Leading coefficient of fixed-grade Res_s(D,Z) at nominal t^557.
 hd,hz=cz(D,3,29),cz(Z,3,34);assert hd.degrees()[4]==5 and hz.degrees()[4]==11 and rd(hd.resultant(hz,4))==0
 print('arithmetic exact t^557 coefficient vanishes: ordinary leading s degrees 5,11 and common resultant zero',i+5,flush=True);return D,R,Z
def subfrac(f,n,h):
 d=f.degrees()[5];return rd(sum(mul(cz(f,5,k),n**k,h**(d-k)) for k in range(d+1)))
@lru_cache(None)
def star(i,law):
 q,F,G,K=shapes('star',i);a=(3*ss-1)/2;q2=exactmon(q,yy-a,5);h=cz(q2,5,1);c=-cz(q2,5,0);n=rd(c+h*ss);assert n.degrees()[4]==0 and h.degrees()[3]==4
 aa,bb=h,n
 while bb:aa,bb=bb,divt(aa,bb)[1]
 assert aa.degrees()[3]==0 and aa
 pp=[subfrac(z,a if law=='alternate' else c,iY if law=='alternate' else h) for z in (F,G,K)];assert [z.degrees()[3:5] for z in pp]==([(10,3),(19,6),(13,5)] if law=='alternate' else [(18,3),(27,6),(21,5)]);print('star exact fifth factorization and coprime h,n; full planes',i+5,law,[z.degrees()[3:5] for z in pp],flush=True);return (*pp,h)
@lru_cache(None)
def cubic_paid(i):
 F,G,K,h=star(i,'cubic');assert {e[0] for e in F.to_dict()}=={1} and {e[0] for e in G.to_dict()}=={0}
 # Homogeneity removes the common v from F before interpolation. Res(F,G)=v^6 Res(F/v,G).
 # Both canonical polynomials have u-degree <=2, giving ordinary interpolation degree <= 18.
 S=fmpq_mpoly_ctx.get(('s','theta'),ordering='lex');Y0=fmpq_poly([0,1]);ds=[]
 for f in (F,G):
  assert f.degrees()[1]<=2;z={}
  for (iv,iu,g,t,s,y),a in f.to_dict().items():
   assert g==y==0;z.setdefault((s,t),[]).append((iu,a))
  ds.append(z)
 def ev(z,u):return S.from_dict({k:sum(a*u**j for j,a in v) for k,v in z.items()})
 ds0=[];nodes=[]
 for j in range(40):
  f,g=[ev(z,j) for z in ds]
  if (f.degrees()[0],g.degrees()[0])!=(3,6):continue
  res=f.resultant(g,0);assert res.degrees()[0]==0;d=res.to_dict();ds0.append(fmpq_poly([d.get((0,k),0) for k in range(res.degrees()[1]+1)]));nodes.append(j)
  if len(nodes)==20:break
 assert len(nodes)==20;J=nodes[:-1];test=0*ds0[-1];vals=[fmpq_poly([]) for _ in range(3)];phi=fmpq_poly([2,-1,-4,1]);wp=fmpq_poly([1])
 for j in J:wp*=Y0-j
 for i0,v in zip(J,ds0):
  f,r=divmod(wp,Y0-i0);assert not r;f=f/f(i0);test+=f(nodes[-1])*v;z=f%phi
  for j in range(3):vals[j]+=z[j]*v
 assert test==ds0[-1];P=rd(tt**6*Y.from_dict({(0,u,0,t,0,0):x for u,w in enumerate(vals) for t,x in enumerate(w.coeffs()) if x}));div=rd(h**8);paid,rem=divt(P,div);assert not rem and rd(paid*div)==P and P.degrees()[3]==181 and paid.degrees()[3]==149
 print('star exact original F,G determinant: true t degree 181, divided original forbidden h^8, degree 149, 19 interpolation sites plus fresh rational holdout',i+5,flush=True);return paid
def modxyz(f,p,v,u):
 S=nmod_mpoly_ctx.get(('t','s','y'),p);ds={}
 for (iv,iu,g,t,s,y),a in f.to_dict().items():
  assert g==0
  w=t,s,y;ds[w]=(ds.get(w,0)+int(a.p)*pow(int(a.q),-1,p)*v**iv*u**iu)%p
 return S.from_dict(ds)
def redplane(f,p,v,u):
 S=nmod_mpoly_ctx.get(('t','s'),p);ds=modxyz(f,p,v,u).to_dict();assert all(y==0 for (t,s,y) in ds);return S.from_dict({(t,s):a for (t,s,y),a in ds.items()})
def un(P,p):
 d=P.to_dict();assert all(s==0 for t,s in d);return nmod_poly([int(d.get((j,0),0)) for j in range(P.degrees()[0]+1)],p)
DEGS={'arithmetic':(364,556),'alternate':(109,173),'cubic':(149,261)}
def final(law,i,p,v,u):
 assert (2*v*v-1)%p==0 and (4*v)%p and (u**3-4*u*u-u+2)%p==0 and (3*u*u-8*u-1)%p
 if law=='arithmetic':fs=arithmetic(i)
 else:fs=star(i,law)[:3]
 a,b,c=[redplane(z,p,v,u) for z in fs];assert [w.degrees() for w in (a,b,c)]==[z.degrees()[3:5] for z in fs];f=un(a.resultant(b,1),p)
 if law=='cubic':
  h=modrr(star(i,law)[3],p,v,u);assert h.degree()==4;f,r=divmod(f,h**8);assert not r and f==modrr(cubic_paid(i),p,v,u)
 g=un((a if law=='arithmetic' else b).resultant(c,1),p);assert (f.degree(),g.degree())==DEGS[law] and f.gcd(g)==1
 print('complete necessary coprime theta pair',law,i+5,p,v,u,f.degree(),g.degree(),flush=True);return f,g
