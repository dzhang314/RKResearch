"""Complete integer diagonal norm, deterministically bounded CRT followed by two fresh tests."""
from source import *
from ctypes import CDLL
import subprocess,tempfile,sys,json
sys.path.insert(0,str(R/'sdirk-eight-depth-eight-clean-double-one-six-field-cover'))
old=SourceFileLoader('clockOneBoundedNorm',str(R/'sdirk-eight-depth-eight-clean-double-one-six-field-cover/projection.py')).load_module()
def full(L,W,d):
 P,Q=[{tuple(map(int,k)):int(x)for k,x in f.to_dict().items()}for f in(L,W)]
 hp,hq=[sum(map(abs,f.values())).bit_length()for f in(P,Q)];a,m,_=old.coeff(P);b,n,_=old.coeff(Q);bnd=hp*n+hq*m;cap=a*n+b*m;N=1<<cap.bit_length();ps,M=old.primes(bnd,N);assert M>2**(bnd+1)
 print('fixed sigma degrees',m,n,'diagonal cap',cap,'grid',N,'L1 bit bounds',hp,hq,'coefficient bound exponent',bnd,'primes',len(ps),'modulus bits',M.bit_length(),flush=True)
 li=CDLL(str(old.compile_(d,'fnorm')));gd=CDLL(str(old.compile_(d,'grid')));lf=old.compile_(d,'lift',['-lgmp']);work=d/'mods';work.mkdir()
 for p,gen in ps:(work/(str(p)+'.u32')).write_bytes(bytes(old.norm(li,P,Q,p,gen)))
 spec=work/'spec';spec.write_text(' '.join(map(str,[len(ps),N,*[p for p,a in ps]]))+'\n');f=work/'coeff';subprocess.run([str(lf),str(spec),str(work),str(f)],check=True);vs=[int(i,16)for i in f.read_text().splitlines()];z=Z(vs);o=next(i for i,v in enumerate(z)if v)
 assert (z.degree(),o)==(4008,210);print('complete original degree',z.degree(),'exact origin order',o,'max coefficient bits',max(abs(i).bit_length()for i in vs),'centered padded hex digest',sha256(f.read_bytes()).hexdigest(),flush=True)
 for p in(65537,786433):
  assert all(t!=p for t,s in ps);r=F([int(x%p)for x in z],p);tick=old.direct_grid(gd,P,Q,p,r);print('fresh original outer equispaced control',p,tick,flush=True)
 return z
def run():
 E,L=read_inputs();W=original_inners(E)
 with tempfile.TemporaryDirectory()as w:z=full(L,W[0],Path(w))
 out=[]
 for p in (1009,1013):
  a,b,c=[outer(L,w,p)for w in W];assert a==F([int(v%p)for v in z],p)
  f=F(list(a)[210:],p);assert f.degree()==3798 and f[0];deg=f.gcd(b).degree();coeff=next(i for i in range(1,64)if f.gcd(b+i*c).is_one());h=(b+coeff*c)%f
  print('proof',p,'raw outer degrees',[q.degree()for q in(a,b,c)],'strict leading/constant',int(f.leading_coefficient()),int(f[0]),'first companion gcd degree',deg,'separator',coeff,'full gcd degree',h.gcd(f).degree(),flush=True)
  out.append(dict(p=p,d=list(map(int,f)),w=list(map(int,h)),co=coeff,outs=[list(map(int,k))for k in(b,c)]))
 return out
if __name__=='__main__':
 x=json.dumps(run(),separators=(',',':'))+'\n';q=D/'controls.json'
 if '--emit'in sys.argv:q.write_text(x)
 else:assert q.read_text()==x
