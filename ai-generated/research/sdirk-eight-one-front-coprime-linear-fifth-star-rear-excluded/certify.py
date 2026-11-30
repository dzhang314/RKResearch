from algebra import *
from crt import complete,radical
from original import exact,basepol,liftbase
from flint import fmpz_poly
from pathlib import Path
import sys,json,hashlib
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/'sdirk-eight-undetected-five-active-ordinary-fourth-sixth-eighth'))
from receipt import vec,emit,crt as crtval
from math import factorial
def main():
 from star_receipts import stock_source
 sh=3;O=exact(sh);data={nm:(den,[[*(int(j) for j in e),int(a)] for e,a in d.items()]) for nm,f in O.items() for den,d,L in [basepol(f)]};H={};pr={};rec={};hashes={}
 dh,hs=data['E'];m=O['E'].degrees()[1];nh=sum(abs(a[-1]) for a in hs)
 for nm in ['diag','qx','pole','f']:
  H[nm]=complete(nm,data,False);A,B,co,rows=H[nm];df,ff=data[nm];n=O[nm].degrees()[1];B0=(1<<((m+n)//2))*factorial(m+n)*nh**n*sum(abs(a[-1]) for a in ff)**m;bits=(2*B0).bit_length();assert prod1([a[0] for a in rows])>2**bits;pr[nm]=(bits,rows);hashes[nm]=[len(A)-1,len(B)-1,sha256(json.dumps([A,B,co],separators=(',',':')).encode()).hexdigest()]
 R=radical(H);assert R.degree()==966;emit(ROOT/'projection-digests.json',json.dumps(hashes,sort_keys=True,separators=(',',':'))+'\n')
 for p,vs in PPL:
  rr=nmod_poly([int(c) for c in R.coeffs()],p);assert rr.degree()==966 and rr.gcd(rr.derivative())==1;rec['etaleAt'+str(p)]=(p,vec(rr,rr.derivative()))
  for v in vs:
   e,f,F,B0,guards,red,nn,params,C=starmod(p,v,sh,False);q0,q1,n,d,ds=params;GG={nm:red(z) for nm,z in guards};GG['f']=f
   def srcmod(nm):
    den,rr=data[nm];return liftbase({(t,w,b):u for t,w,b,u in rr},p,2*v)
   assert (dh%p) and srcmod('E')==dh*e
   for nm,(aa,bb,co,rows) in H.items():
    den=data[nm][0];nnn=O[nm].degrees()[1];y0=GG[nm];assert y0.degrees()[1]==nnn and (den*co)%p and srcmod(nm)==den*y0
    pol=nmod_poly(aa,p)+2*v*nmod_poly(bb,p);assert nn(y0)*pow(dh,nnn,p)*pow(den,m,p)==int(co)*pol and pol.degree()==max(len(aa),len(bb))-1
   zval=residues(p,v,sh,e,f,F,B0,guards,red,nn,params,crtval);key='v'+str(v)+'At'+str(p)
   for nm,z in zip(('Ordinary','PoleLift'),zval):rec[key+nm]=(p,vec(*z))
 assert len(rec)==10;emit(ROOT/'receipts.json',json.dumps(rec,sort_keys=True,separators=(',',':'))+'\n');emit(ROOT/'height-primes.json',json.dumps(pr,sort_keys=True,separators=(',',':'))+'\n');stock_source(pr,rec)
def prod1(x):
 p=1
 for y in x:p*=y
 return p
if __name__=='__main__':main()
