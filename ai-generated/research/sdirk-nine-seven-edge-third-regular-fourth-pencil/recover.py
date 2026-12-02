from lift import run,liftq
import sys,os,json,gzip,time
from math import isqrt,gcd
from pathlib import Path
PRIME=1000723403;ROOTS=[81841603,355553436,375960106,418520315,431652842,532440838,810214520,996709960]
def recur(s,depth,loc,ctx):
 # Descend until the integer residues; interpolate K coefficient by 8 lifted diagonal embeddings and rationally reconstruct.
 if isinstance(s[0],list):
  if len(set(map(len,s)))!=1:raise ArithmeticError(('degree loss',loc,list(map(len,s))))
  return [recur([a[j]for a in s],depth+1,loc+(j,),ctx)for j in range(len(s[0]))]
 mod,rows,lim,stat=ctx;v=[sum(a*r for a,r in zip(s,row))%mod for row in rows];ar=[]
 for i,z in enumerate(v):
  if not z:ar.append('0');continue
  if z==1:ar.append('1');continue
  aa,bb=mod,z;uu,vv=0,1
  while bb>lim:
   q=aa//bb;aa,bb=bb,aa-q*bb;uu,vv=vv,uu-q*vv
  if vv<0:bb=-bb;vv=-vv
  if vv>lim or (bb-z*vv)%mod:raise ArithmeticError(('insufficient precision',loc,i))
  if gcd(bb,vv)!=1:raise ArithmeticError('reconstruct not reduced')
  stat[0]=max(stat[0],abs(bb).bit_length(),vv.bit_length())
  ar.append(str(bb)if vv==1 else str(bb)+'/'+str(vv))
 while ar and ar[-1]=='0':ar.pop()
 return ar
def do(n,phase,scale,save):
 p=PRIME;mod=p**n;rs=[liftq(q,p,n)for q in ROOTS];lag=[]
 for i,q in enumerate(rs):
  f=[1];den=1
  for j,h in enumerate(rs):
   if i==j:continue
   a=[0]*(len(f)+1)
   for k,x in enumerate(f):a[k]=(a[k]-h*x)%mod;a[k+1]=(a[k+1]+x)%mod
   f=a;den=den*(q-h)%mod
  v=pow(den,-1,mod);lag.append([t*v%mod for t in f])
 ranks=[run(p,q,n,4,False)for q in ROOTS]
 stat=[0];ctx=mod,list(zip(*lag)),isqrt(mod//2),stat
 out={k:recur([r[k]for r in ranks],0,(k,),ctx)for k in ranks[0]}
 raw=json.dumps(out,separators=(',',':')).encode()
 assert raw==gzip.decompress(Path(__file__).with_name('pencil.json.gz').read_bytes())
 print('eight simple roots modulo',p,'Newton lifted to exponent',n,'modulus bits',mod.bit_length(),'symmetric unique reconstruction radius bits',ctx[2].bit_length())
 print('every recovered coefficient byte agrees with the full original-field archive; maximum bits',stat[0])
if __name__=='__main__':do(40,4,0,None)
