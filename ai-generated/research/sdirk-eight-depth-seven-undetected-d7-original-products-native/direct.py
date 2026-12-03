"""Independent original quotient-algebra and finite-grid replay. Does not import any native generator."""
from pathlib import Path
import argparse,ast,gzip,hashlib,json,re,subprocess,sys
from flint import fmpq_poly as Q
sys.set_int_max_str_digits(0)
def replay(repo,source,d):
 old=repo/'ai-generated/research/sdirk-eight-depth-seven-undetected-two-donor-products'
 archive=old/'original-witness.json.gz';blob=gzip.decompress(archive.read_bytes())
 assert hashlib.sha256(blob).hexdigest()=='8745c7d48ab83519d7322b6ded4b46fd78424220feb8eb25a7d611df3832ae94'
 record=next(v for v in json.loads(blob) if v['d']==d)
 # The old independent verifier rebuilds the original tree integrals and every coefficient from scratch.
 oldread=subprocess.check_output([sys.executable,'-Bu',str(old/'direct.py'),'--repo',str(repo),'--witness',str(archive)])
 assert hashlib.sha256(oldread).digest()==hashlib.sha256((old/'direct-exact.txt').read_bytes()).digest()
 fallbacks=repo/'ai-generated/lean/RKCert/ReviewedNative'
 facts=json.loads((repo/'ai-generated/research/sdirk-eight-ten-stage-depth-seven-finite-real-diagonals/candidates.json').read_text())['factors']
 mod=Q(facts['d'+str(d)]);src=(fallbacks/f'SDIRK8DelayedPhaseData{d}.lean').read_text()
 def given(key):
  def get(s):return re.search('^def '+key+s+' : [^:]+:=(.*)$',src,re.M)[1]
  return (Q(ast.literal_eval(get('N')))/int(get('D')))%mod
 if d==7:
  shift,product=given('shift7'),given('product7');s0=product-shift;s1=1+shift
 else:s0=s1=Q(0)
 class F:
  def __init__(self,a=0,b=0):
   if isinstance(a,F):self.a,self.b=a.a,a.b
   else:self.a,self.b=Q(a)%mod,Q(b)%mod
  def __add__(self,y):y=F(y);return F(self.a+y.a,self.b+y.b)
  __radd__=__add__
  def __neg__(self):return F(-self.a,-self.b)
  def __sub__(self,y):return self+-F(y)
  def __rsub__(self,y):return F(y)-self
  def __mul__(self,y):
   y=F(y);v=self.b*y.b;return F(self.a*y.a+s0*v,self.a*y.b+self.b*y.a+s1*v)
  __rmul__=__mul__
  def __eq__(self,y):y=F(y);return self.a==y.a and self.b==y.b
 def dec(a):return F(Q(a[1])/a[0],Q(a[2])/a[0])
 def data(prefix):
  D={}
  for item in sorted([*(source.glob(prefix+'Atoms*.lean')),source/(prefix+'Data.lean')]):
   for name,den,a,b in re.findall(r'^def (\w+) : Form:=atom ([0-9]+) (\[[-0-9,]*\]) (\[[-0-9,]*\])$',item.read_text(),re.M):
    assert not name in D;D[name]=dec([int(den)+1,ast.literal_eval(a),ast.literal_eval(b)])
  return D
 def ev(w,t):
  ans=F()
  for v in reversed(w):ans=ans*t+v
  return ans
 def hull(v):
  out=[F(1)]
  for x in v:
   tmp=[F()]*(len(out)+1)
   for k,y in enumerate(out):tmp[k+1]+=y;tmp[k]-=x*y
   out=tmp
  return out
 def read(w,nodes,k=0):return sum((a*w[k+i] for i,a in enumerate(hull(nodes))),F())
 D=data(f'SDIRK8BlindFile{d}');J=data(f'SDIRK8BlindReads{d}');Z=data(f'SDIRK8BlindBez{d}')
 arr=lambda k:list(map(dec,record[k]));M,V,Y2,SQ=map(arr,('M','V','Y','square'));fixed=arr('fixed');ra,ri,di=map(arr,('ratio','ratioInv','denInv'));P,B,L,R=map(arr,('P','reflect','left','right'))
 for key,vals in [('a',P),('b',B),('l',L),('r',R)]:assert all(Z[key+str(i)]==v for i,v in enumerate(vals))
 for key,vals in [('m',M),('v',V),('sq',SQ),('y',Y2)]:assert all(J['sample_'+key+str(i)]==v for i,v in enumerate(vals))
 for key,vals in [('di',di),('ri',ri),('rho',arr('rho')),('eps',arr('eps')),('ratio',ra),('iu',arr('inverses')),('rfix',arr('rfix'))]:assert all(D[key+str(i)]==v for i,v in enumerate(vals))
 for k in range(12):
  assert sum((A[k-i]*H[i] for A,H in [(P,L),(B,R)] for i in range(6) if 0<=k-i<7),F())==int(k==0)
 free=[F(n) for n in range(7)]+[F(Q([1])/2),F(Q([-7])/3),F(Q([0,1])),*fixed]
 num=0
 for n,t in enumerate(free):
  v=2-t
  def raw(t):
   v=2-t;ms=[];us=[];cor=F()
   for i,xi in enumerate(fixed):
    extra=fixed[:i]+fixed[i+1:];ms.append(read(M,[t,v,*extra]));us.append(read(V,[t,v,*extra]))
    cor+=D['rfix'+str(i)]*di[i]*ev(hull(extra),t)*ms[-1]
    if n<7 and t==F(n):
     assert D[f'v_n{n}Wfix{i}']==ms[-1]
     if f'v_n{n}Vfix{i}' in D:assert D[f'v_n{n}Vfix{i}']==us[-1]
   lam=ra[1]*ms[1]-us[1];assert us[0]+lam==ra[0]*ms[0]
   mu=read(M,[v,*fixed]);nu=read(V,[v,*fixed]);H=ev(hull(fixed),t)*(SQ[1]-v*SQ[0])+cor;u=ev(arr('Uj'),t)
   if n<7 and t==F(n):
    assert D[f'v_grid{n}u']==u and D[f'v_lambda{n}']==lam and D[f'v_nH{n}']==H
    assert D[f'v_n{n}Wdon']==mu and D[f'v_n{n}Vdon']==nu
   return H*(nu+lam)-u*mu*mu
  a,b=raw(t),raw(v);assert a==ev(P,t) and b==ev(P,v)==ev(B,t)
  assert a*ev(L,t)+b*ev(R,t)==1
  if n<7:assert D[f'v_sampleRaw{n}']==a and D[f'v_sampleReflect{n}']==b
 print('original independent agreement at d',d,':',len(free),'donor coordinates (including all fixed sites); original and reflected raw products and Bezout value 1 at each')
 print('all 12 original coefficient identities, both original squares, nine fixed ratios/inverse denominators, four Y/C charges and both unsaturated sextic coefficient banks matched')
 print('independent original rooted-integral/witness replay stdout SHA256',hashlib.sha256(oldread).hexdigest())
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--repo',type=Path,required=True);p.add_argument('--sources',type=Path);p.add_argument('--degree',type=int,choices=(7,28),required=True);o=p.parse_args()
 replay(o.repo,o.sources or o.repo/'ai-generated/lean/RKCert/ReviewedNative',o.degree)
