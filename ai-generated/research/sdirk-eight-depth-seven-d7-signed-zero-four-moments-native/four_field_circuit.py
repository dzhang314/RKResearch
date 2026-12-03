"""Signed two-coordinate Kronecker checks with lcm-aligned sums. All leaves remain exact."""
from pathlib import Path
from flint import fmpq_poly as Q
import ast,gzip,hashlib,importlib.util,json,math,re,sys
sys.set_int_max_str_digits(0)
def norm(f):return sum(abs(int(i)) for i in f)
def zs(f):return '['+','.join(str(int(w)) for w in f)+']'
def section(imports,ns):
 return 'module\n\n'+''.join('public import RKCert.ReviewedNative.'+v+'\n' for v in imports)+'\n@[expose] public section\nnamespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.'+ns+'\nopen QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare\nvariable {K : Type*} [Field K] [CharZero K]\n\n'
def end(ns):return '\nend RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.'+ns+'\n'
class Scalar:
 def __init__(self,C,n,a,b,k,l,raw,sem,proofs=()):
  self.ctx,self.n,self.a,self.b,self.k,self.l=C,int(n),Q(a),Q(b),int(k),int(l)
  self.raw,self.sem,self.pf=raw,sem,tuple(proofs)
 def cast(x,v):return v if isinstance(v,Scalar) else x.ctx.integer(v)
 def __add__(x,y):
  y=x.cast(y);C=x.ctx;n=math.lcm(x.n,y.n);p=n//x.n;q=n//y.n
  return Scalar(C,n,p*x.a+q*y.a,p*x.b+q*y.b,p*x.k+q*y.k,p*x.l+q*y.l,'(together '+x.raw+' '+y.raw+')','('+x.sem+'+'+y.sem+')',x.pf+y.pf)
 __radd__=__add__
 def scale(x,k):
  return Scalar(x.ctx,x.n,k*x.a,k*x.b,abs(k)*x.k,abs(k)*x.l,'(smul ('+str(k)+') '+x.raw+')','(('+str(k)+':K)*'+x.sem+')',x.pf)
 def __neg__(x):return x.scale(-1)
 def __sub__(x,y):
  y=x.cast(y);return Scalar(x.ctx,x.n*y.n,x.a*y.n-y.a*x.n,x.b*y.n-y.b*x.n,x.k*y.n+y.k*x.n,x.l*y.n+y.l*x.n,'(minus '+x.raw+' '+y.raw+')','('+x.sem+'-'+y.sem+')',x.pf+y.pf)
 def __rsub__(x,y):return x.cast(y)-x
 def __mul__(x,y):
  y=x.cast(y);C=x.ctx;n,s,t=C.law
  return Scalar(C,n*x.n*y.n,n*x.a*y.a+t*x.b*y.b,n*(x.a*y.b+x.b*y.a)+s*x.b*y.b,
    n*x.k*y.k+norm(t)*x.l*y.l,n*(x.k*y.l+x.l*y.k)+norm(s)*x.l*y.l,
    '(prod lawC '+x.raw+' '+y.raw+')','('+x.sem+'*'+y.sem+')',x.pf+y.pf)
 def __rmul__(x,y):return x.cast(y)*x
 def pow2(x):
  y=x*x;y.raw='(pw lawC '+x.raw+' 2)';y.sem='('+x.sem+'^2)';return y
 def value(x):return x.ctx.E(x.a/x.n,x.b/x.n)
class Context:
 def __init__(self,repo,d,zr,src):
  ai=repo/'ai-generated';self.d=d;self.zr=zr;self.tag='Q'+str(d)+('Z' if zr else 'L');self.ns='Four'+self.tag;self.prefix='SDIRK8Four'+self.tag
  def parse(k):
   n=lambda f:re.search(r'^def '+k+f+r' : \w+:=(.*)$',(src/f'SDIRK8DelayedPhaseData{d}.lean').read_text(),re.M)[1]
   return Q(ast.literal_eval(n('N'))),int(n('D'))
  f=ai/'research/sdirk-eight-depth-seven-bilateral-five-site-square-native/original.py'
  spec=importlib.util.spec_from_file_location('five',f);old=importlib.util.module_from_spec(spec);spec.loader.exec_module(old)
  self.E,self.gval,self.xval,self.yval=old.phase(repo,d)
  self.mod=Q(json.loads((ai/'research/sdirk-eight-ten-stage-depth-seven-finite-real-diagonals/candidates.json').read_text())['factors']['d'+str(d)])
  if d==7:
   sh,k=parse('shift7');p,n=parse('product7');assert n==2*k;self.law=(n,n+2*sh,p-2*sh)
  else:self.law=(1,Q(0),Q(0))
  self.case='Case.seven' if d==7 else 'Case.twentyEight'
  self.decls={};self.items=[];self.sems=[];self.stats=[];self.src=src
 def atom(self,name,n,a,b,sem=None,pf=()):
  a,b=Q(a),Q(b);return Scalar(self,n,a,b,norm(a),norm(b),name,sem or '(val '+name+' g z)',pf)
 def integer(self,i):return self.atom('(castP ['+str(i)+'])',1,i,0,str(i),('int_val',))
 def rational(self,i,j):
  if j==1:return self.integer(i)
  k=f'q{i}d{j}';return self.atom(k,j,i,0)
 def ext(self,name,val,sem=None,pf=()):
  n=math.lcm(int(val.a.denom()),int(val.b.denom()));return self.atom(name,n,val.a*n,val.b*n,sem,pf)
 def stored(self,name,val,sem=None,pf=()):
  x=self.ext(name,val,sem,pf);line=f'def {name} : Form:=atom {x.n-1} {zs(x.a)} {zs(x.b)}\n'
  if name in self.decls:assert self.decls[name]==line
  else:self.decls[name]=line
  return x
 def inherited(self,side,k,semantic=None,proofs=()):
  nm=f'D{self.d}'+('R' if side else 'F')
  f=(self.src/('SDIRK8DonorFit'+nm+'Data.lean')).read_text()
  m=re.search(r'^def v_'+k+r' : Form:=atom ([0-9]+) (\[[-0-9,]*\]) (\[[-0-9,]*\])$',f,re.M)
  name=nm+'.v_'+k
  return self.atom(name,int(m[1])+1,Q(ast.literal_eval(m[2])),Q(ast.literal_eval(m[3])),semantic,proofs)
 def bounds(self,x,y):
  bits=slots=1
  for p,v,b,h in ((x.a,y.a,x.k,y.k),(x.b,y.b,x.l,y.l)):
   poly=p*y.n-v*x.n;q,rem=divmod(poly,self.mod);assert rem==0 and q.denom()==1
   bits=max(bits,(b*y.n+h*x.n+norm(q)*norm(self.mod)).bit_length()+1);slots=max(slots,q.degree()+1)
  return bits,slots
 def pay(self,name,x,y=None,sem=None,semantic_proof=None):
  """Keep each semantic name abstract so later chains need only one-step rewrite.
  An optional semantic equality lets its public name stand for a short formal expression."""
  k='v_'+name
  if y is None:y=self.stored(k,x.value())
  else:assert x.value()==y.value(),name
  bits,slots=self.bounds(x,y);self.stats.append((bits,slots,name))
  ps=list(dict.fromkeys(x.pf))
  simp=['r_'+name,'minus_val','together_val','prod_val _ _ _ _ _ p.upper','smul_val','pw_val _ _ 2 _ _ p.upper','int_val','Int.cast_ofNat','Int.cast_neg','Int.cast_one','Int.cast_zero']+ps
  core=(f'def r_{name} : Form:={x.raw}\nset_option exponentiation.threshold {max(256,1<<(bits-1).bit_length())} in\n'
        'set_option maxRecDepth 65536 in\nset_option maxHeartbeats 16000000 in\n'
        f'theorem c_{name} : check (poly cs) {bits} {slots} r_{name} {y.raw}=true:=by decide\n')
  g=x.sem if sem is None else sem
  core+=f'def s_{name} (g z : K) : K:={g}\n'
  core+=f'theorem h_{name} (g z : K) (p : Point cs g z) : val {y.raw} g z=s_{name} g z := by\n'
  core+=f'  have v:=(reflect_eq _ _ _ g z p.base c_{name}).symm\n'
  if semantic_proof is None:
   core+='  simpa only [s_'+name+','+','.join(simp)+'] using v\n'
  else:
   core+="  simp only ["+','.join(simp)+"] at v\n  exact v.trans (by "+semantic_proof+")\n"
  self.items.append(core)
  return self.atom(y.raw,y.n,y.a,y.b,'(s_'+name+' g z)',('h_'+name+' g z p',))
 def put(self,folder,name,text): (folder/(name+'.lean')).write_text(text.strip()+'\n')
 def emit(self,folder,per=3):
  p=self.prefix;n=self.ns;case=self.case;prev=p+'Data'
  head=['SDIRK8FourMomentPhysicalAdapter','QuadraticPackedAlignedSum']+getattr(self,'imports',[])
  buf=f'abbrev cs : Case:={case}\nabbrev lawC : Law:=law cs\n\n';idx=0
  for decl in self.decls.values():
   if len(buf)+len(decl)>180000:
    nm=p+'Atoms%02d'%idx;self.put(folder,nm,section(head,n)+buf+end(n));head=[nm];buf='';idx+=1
   buf+=decl+'\n'
  self.put(folder,prev,section(head,n)+buf+getattr(self,'prelude','')+end(n))
  for k in range(0,len(self.items),per):
   nm=p+f'Page{k//per:03d}';self.put(folder,nm,section([prev],n)+'\n'.join(self.items[k:k+per])+end(n));prev=nm
  for suffix,txt in self.sems:
   nm=p+suffix;self.put(folder,nm,section([prev],n)+txt+end(n));prev=nm
  return prev
def archive(repo,src,d,zr):
 C=Context(repo,d,zr,src)
 f=repo/'ai-generated/research/sdirk-eight-depth-seven-four-linear-defect-moments/original-witness.json.gz'
 row=next(t for t in json.loads(gzip.decompress(f.read_bytes())) if t['d']==d and t['zeroR']==zr)
 dec=lambda q:C.E(Q(q[1])/q[0],Q(q[2])/q[0]);return C,row,dec
