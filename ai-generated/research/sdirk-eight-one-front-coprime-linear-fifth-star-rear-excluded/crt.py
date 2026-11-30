from original import *
from flint import fmpz_poly as ZP
import hashlib
sys.set_int_max_str_digits(0)
def proths():
 for k in range(2**17+1,2**21,2):
  p=(k<<40)+1
  for a in (3,5,7,11,13,17,19,23,29,31):
   if pow(a,(p-1)//2,p)==p-1:
    assert 0<k<2**40 and p<2**80;z=pow(a,(p-1)//8,p);d=(z+pow(z,-1,p))%p;assert d*d%p==2;yield (p,a,d);break
def unipol(A):
 d=A.to_dict();assert all(i[1]==0 for i in d)
 return [int(d.get((i,0),0)) for i in range(1+A.degrees()[0])]
def complete(name,base,printprog=True):
 dh,hs=base['E'];df,fs=base[name];h={(i,j,v):a for i,j,v,a in hs};f={(i,j,v):a for i,j,v,a in fs};m=max(j for i,j,v in h);n=max(j for i,j,v in f);dt=max(i for i,j,v in h)*n+max(i for i,j,v in f)*m;B=(1<<((m+n)//2))*factorial(m+n)*sum(map(abs,h.values()))**n*sum(map(abs,f.values()))**m;acc=[[0]*(dt+1) for _ in range(2)];M=1;logs=[]
 for p,a,delta in proths():
  if dh*df%p==0:continue
  res=[]
  for sign in (delta,-delta):
   x=liftbase(h,p,sign);y=liftbase(f,p,sign);assert x.degrees()[1]==m and y.degrees()[1]==n
   ds=unipol(x.resultant(y,1));assert len(ds)<=dt+1;res.append(ds+[0]*(dt+1-len(ds)))
  aa,bb=res;i2=pow(2,-1,p);idr=pow(2*delta,-1,p);im=pow(M,-1,p);new=[[(l+r)*i2%p for l,r in zip(aa,bb)],[(l-r)*idr%p for l,r in zip(aa,bb)]]
  for cur,rs in zip(acc,new):
   for j,r in enumerate(rs):cur[j]+=M*(((r-cur[j])%p)*im%p)
  M*=p;logs.append([p,a,delta])
  if printprog and len(logs)%50==0:print('crt progress',name,len(logs),M.bit_length(),B.bit_length(),flush=True)
  if M>2*B:break
 assert M>2*B and len({p for p,a,delta in logs})==len(logs);A,Bp=[ZP([c if c<=M//2 else c-M for c in v]) for v in acc];assert max(abs(int(w)) for P in (A,Bp) for w in P.coeffs())<=B
 g=A.content().gcd(Bp.content());assert g>0;A=A//g;Bp=Bp//g
 print('original complete norm',name,dt,A.degree(),Bp.degree(),'prime-count',len(logs),M.bit_length(),'height',(2*B).bit_length(),'content bits',g.bit_length(),flush=True)
 return list(map(int,A.coeffs())),list(map(int,Bp.coeffs())),int(g),logs
def primitive(q):return q//q.content()
def rad(q):
 g=q.gcd(q.derivative());return primitive(q//g)
def radical(D):
 R=ZP([1]);counts={}
 for nm,(a,b,c,l) in D.items():
  u,v=ZP(a),ZP(b);n=primitive(u*u-2*v*v);s=rad(n);R=(R//R.gcd(s))*s;counts[nm]=(n.degree(),s.degree());print('original conjugate norm/squarefree',nm,counts[nm],flush=True)
 print('original etale combined cardinal',R.degree(),flush=True)
 for p in (20353,28921,38833,39503,65537):
  X=nmod_poly([int(c)%p for c in R.coeffs()],p);print('etale reduction',p,X.degree(),X.gcd(X.derivative()).degree(),flush=True)
 return R
