"""Full bounded integer norm by CRT, then two entirely fresh characteristic controls."""
from fits import *
from flint import fmpz_poly as Z,nmod_poly as F,nmod_mpoly_ctx as MF
from ctypes import c_uint32,CDLL
from sympy import isprime
from functools import reduce
import tempfile,bz2,subprocess
U=c_uint32
def sparse(z):return {(int(i),int(j)):int(y)for(i,j,k),y in z.to_dict().items()}
def coeff(f):
 di=max(i for i,j in f);vi=max(j for i,j in f);return di,vi,[f.get((i,j),0)for j in range(vi+1)for i in range(di+1)]
def reparam(f):
 di,vi,_=coeff(f);r={}
 for i in range(di+1):
  z=Z([f.get((i,j),0)for j in range(vi+1)])(Z([1,1]))*2**(di-i)
  for j,t in enumerate(z):
   if t:r[i,j]=int(t)
 c=reduce(gcd,r.values());t={ij:a//c for ij,a in r.items()};return t,c
def primes(bits,n):
 M=1;r=[];k=((1<<31)-2)//n
 while M.bit_length()<=bits+1:
  p=1+k*n;k-=1
  if not isprime(p):continue
  a=2
  while pow(a,(p-1)//2,p)==1:a+=1
  assert pow(a,(p-1)//2,p)==p-1
  r.append((p,a));M*=p
 return r,M
def compile_(work,name,link=[]):
 out=work/(name if link else name+'.so')
 cmd=['cc','-O3',*([]if link else['-shared','-fPIC']),str(D/(name+'.c')),*link,'-o',str(out)]
 subprocess.run(cmd,check=True);return out
def norm(lib,P,Q,p,gen):
 da,va,a=coeff(P);db,vb,b=coeff(Q);N=1<<(da*vb+db*va).bit_length();assert(p-1)%N==0
 inp=lambda z:(U*len(z))(*[x%p for x in z]);out=(U*N)()
 assert lib.norm(p,gen,N,da,va,inp(a),db,vb,inp(b),out)==0
 return out
def boundaries():
 raw=facts();K=ZZ.get(('g','v'));read=lambda k:K.from_dict({(i,j):int(a)for i,j,a in raw[k]});d=read('D42');allf={};groups={}
 for key in ('L','D9','D48'):
  z=d.resultant(read(key),1);dct=z.to_dict();u=Z([int(dct.get((j,0),0))for j in range(z.degrees()[0]+1)]);ff=u.factor()[1];groups[key]=[(int(a.degree()),int(m))for a,m in ff]
  if key=='L':allf['72']=next(a for a,m in ff if a.degree()==72);allf['42']=next(a for a,m in ff if a.degree()==42)
  elif key=='D9':allf['84']=next(a for a,m in ff if a.degree()==84)
  else:
   for a,m in ff:
    if a.degree()==3:allf['3:'+str(m)]=a
 return allf,groups
def bg(s):
 n=s.degree();a=Z([int(y)*2**(n-i)for i,y in enumerate(s)]);return a//a.content()
def direct_grid(lib,P,Q,p,target):
 d,va,aa=coeff(P);e,vb,bb=coeff(Q);N=d*vb+e*va+1;assert N<p and target.degree()<N
 def ev(h,k,a):
  out=(U*(N*(k+1)))();lib.grid(p,N,h,k+1,(U*len(a))(*[y%p for y in a]),out);return out
 A,B=ev(d,va,aa),ev(e,vb,bb);av,bv=va+1,vb+1;drops=[0,0,0,0]
 for j in range(N):
  a=F(A[j*av:(j+1)*av],p);b=F(B[j*bv:(j+1)*bv],p);ma=a.degree();mb=b.degree()
  drops[(ma<va)+2*(mb<vb)]+=1
  if ma<0 or mb<0 or (ma<va and mb<vb):z=0
  else:z=int(a.resultant(b))*pow(int(a.leading_coefficient()),vb-mb,p)*pow(int(b.leading_coefficient()),va-ma,p)*(-1 if (va-ma)*vb%2 else 1)%p
  assert int(target(j))==z
 return [N,drops]
def main(work):
 qa,info=build();ee,ge=heads();print('true height-two and height-three fits:',json.dumps(info,separators=(',',':')),flush=True)
 raw=facts();D42={(i,j):int(a)for i,j,a in raw['D42']};inner=sparse(ee.resultant(qa[0],2));assert len(inner)==49847
 P,c0=reparam(D42);Q,c1=reparam(inner);bp,bq=[sum(abs(y)for y in z.values()).bit_length()for z in (P,Q)]
 da,va,_=coeff(P);db,vb,_=coeff(Q);bound=vb*bp+va*bq;N=1<<(da*vb+db*va).bit_length()
 assert((da,va),(db,vb),bp,bq,bound,N)==((42,18),(357,153),100,839,30402,16384)
 print('G=2g,V=v-1 content divisors',c0,c1,'; L1 bits',bp,bq,'; bound',bound,flush=True)
 lib=CDLL(str(compile_(work,'fnorm')));grid=CDLL(str(compile_(work,'grid')));lp=compile_(work,'lift',['-lgmp']);prs,M=primes(bound,N)
 assert(len(prs),M.bit_length())==(983,30412)and M>2**(bound+1)
 # The work directory is disposable. Never trust a preexisting prime residue in a proof run.
 dump=work/'residues';dump.mkdir(exist_ok=False)
 for p,gen in prs:
  (dump/(str(p)+'.u32')).write_bytes(bytes(norm(lib,P,Q,p,gen)))
 spec=dump/'mods.txt';spec.write_text(' '.join(map(str,[len(prs),N,*[p for p,_ in prs]]))+'\n')
 target=dump/'norm.hex';subprocess.run([str(lp),str(spec),str(dump),str(target)],check=True)
 hs=sha256(target.read_bytes()).hexdigest();cf=[int(s,16)for s in open(target)];original=Z(cf);cnt=original.content();val=next(j for j,y in enumerate(cf)if y)
 assert (len(cf),original.degree(),max(abs(y).bit_length()for y in cf),val,cnt.bit_length(),hs)==(N,11576,24832,1140,1804,'345ff45522ee09433ab96cb399d135ebfc6f1553c8a793f8a8a10d8d9ef1e964')
 print('983 primes, CRT modulus bit length 30412; exact degree 11576, origin order 1140, max coefficient 24832 bits, content 1804 bits',flush=True);print('padded centered-hex SHA256',hs,flush=True)
 factors,groups=boundaries();assert json.loads((D/'fields.json').read_text())=={k:list(map(str,f))for k,f in factors.items()};print('original boundary norm factorizations',groups,flush=True)
 wts={'72':9,'42':18,'84':3,'3:1':3,'3:2':6,'3:3':9};assert set(wts)==set(factors)
 fac=prod((bg(factors[k])**m for k,m in wts.items()),start=Z([1]));h=Z(list(original//cnt)[val:]);co,rr=divmod(h,fac);assert rr.is_zero()and co.degree()==8726
 print('exact Z[G] factor division: origin 1140, 72^9,42^18,84^3, cubics ^3,^6,^9; cofactor degree 8726',flush=True)
 controls=[]
 for p0 in (65537,786433):
  assert all(p!=p0 for p,_ in prs)
  gen=next(i for i in range(2,p0)if pow(i,(p0-1)//2,p0)==p0-1)
  red0=F([int(y%p0)for y in cf],p0);red=F([int(y%p0)for y in co],p0);assert red.degree()==8726
  zz=F(list(norm(lib,P,Q,p0,gen)),p0);assert zz==red0
  vg=direct_grid(grid,P,Q,p0,red0);assert vg[0]==12853
  for q in factors.values():assert red.gcd(F(list(map(int,bg(q))),p0)).is_one()
  K=MF.get(('g','v','x'),p0);mf=lambda z:K.from_dict({ij:int(y)%p0 for ij,y in z.to_dict().items()})
  roles=[];ticks=[vg]
  for e,f in [(ge,qa[0]),(ee,qa[1]),(ge,qa[1])]:
   a,b=mf(e),mf(f);assert (a.degrees()[2],b.degrees()[2])==(3,f.degrees()[2]);r=sparse(a.resultant(b,2));assert max(j for i,j in r)==e.degrees()[2]*f.degrees()[1]+f.degrees()[2]*e.degrees()[1]
   z=F(list(norm(lib,D42,r,p0,gen)),p0);ticks.append(direct_grid(grid,D42,r,p0,z));z=F([int(y)*pow(2,-i,p0)%p0 for i,y in enumerate(z)],p0)
   if len(roles)==1:
    # Explicitly link the final finite Bezout check to the actual degree-1960 intermediate.
    small=z%red;original_pair=red,small
   red=red.gcd(z);roles.append(red.degree())
  assert roles==[1960,0,0];assert original_pair[0].gcd(original_pair[1]).is_one()
  i,j=original_pair
  cert=json.loads((D/'final-units.json').read_text())[(65537,786433).index(p0)];assert cert==[p0,list(map(int,i)),list(map(int,j))]
  while j.degree()>28:i,j=j,i%j
  controls.append([p0,list(map(int,i)),list(map(int,j))])
  print('fresh full NTT and unrelated equispaced FLINT padded scalar checks',p0,ticks,'residual gcd staircase',roles,flush=True)
 return controls
if __name__=='__main__':
 work=Path(sys.argv[1]).resolve();work.mkdir(parents=True,exist_ok=True);assert not list(work.iterdir())
 controls=main(work);j=json.dumps(controls,separators=(',',':'))+'\n'
 if '--emit' in sys.argv:(D/'controls.json').write_text(j)
 else:assert(D/'controls.json').read_text()==j
