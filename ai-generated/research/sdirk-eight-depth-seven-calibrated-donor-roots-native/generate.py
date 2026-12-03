"""Original d7/d28 polynomial arithmetic, with individually checked rational two-coordinate gates."""
import argparse,ast,importlib.util,json,math,re,sys
from pathlib import Path
from flint import fmpq_poly as Q
P=argparse.ArgumentParser();P.add_argument('--repo',required=True,type=Path);P.add_argument('--emit',type=Path);a=P.parse_args()
sys.set_int_max_str_digits(0)
repo=a.repo.resolve();ai=repo/'ai-generated'
mod=ai/'research/sdirk-eight-depth-seven-bilateral-five-site-square-native/original.py'
spec=importlib.util.spec_from_file_location('old',mod);old=importlib.util.module_from_spec(spec);spec.loader.exec_module(old)
factors=json.loads((ai/'research/sdirk-eight-ten-stage-depth-seven-finite-real-diagonals/candidates.json').read_text())['factors']
def fieldSource(d,k):
 s=(ai/('lean/RKCert/ReviewedNative/SDIRK8DelayedPhaseData%d.lean'%d)).read_text()
 find=lambda l:re.search('^def '+k+l+r' : \w+:=(.*)$',s,re.M).group(1)
 return Q(ast.literal_eval(find('N'))),int(find('D'))
def put(n,s):
 if a.emit:(a.emit/(n+'.lean')).write_text(s.strip()+'\n')
def norm(q):return sum(abs(int(v)) for v in q)
def zlist(p):
 assert p.denom()==1
 return '['+','.join(str(int(z)) for z in p)+']'
def jet(r,c):
 g=Q([0,1]);h=[None];s=h*3;t=h*4;e=h*2+[Q(c)];l=[Q(c)]+h*2
 def read(w):
  q=[Q(1)]
  for m in w:
   v=[Q(0) for _ in range(len(q)+1)]
   for j,u in enumerate(q):
    v[j]-=u*(g if m is None else m);v[j+1]+=u/(j+1) if m is None else u
   q=v
  return 40320*sum((v/(i+1) for i,v in enumerate(q)),Q(0))
 F=lambda w:read(t+s)*read(w+l)-read(t+l)*read(w+s)
 R=lambda w:read(s+t)*read(e+w)-read(e+t)*read(s+w)
 return ([(-1)**i*R([1-g]*i) for i in range(5)]+[R(h*2),-R([1-g]+h*2)] if r else
         [F([g]*i) for i in range(5)]+[F(h*2),F(h*2+[g])])
near=['g','h','j','m0','m1','m2','m3','m4','y0','y1']
ops=[
 ('gap','h-j'),('wa','y1-j*y0'),('wb','h*y0-y1'),
 ('kh','g**2+2*g*h-h**2'),('kj','g**2+2*g*j-j**2'),
 ('sq','m4-4*g*m3+2*g**2*m2+4*g**3*m1+g**4*m0'),
 ('w','gap**2*sq+4*gap*(kh*wa+kj*wb)'),('ca','4*wa**2'),('cb','4*wb**2'),
 ('mx','m4-(2*g+j)*m3+(2*g*j+0-g**2)*m2-(0-g**2)*j*m1'),
 ('my','m4-(2*g+h)*m3+(2*g*h+0-g**2)*m2-(0-g**2)*h*m1'),
 ('ux','m2-j*m1'),('uy','m2-h*m1'),
 ('dx','h*(h**2-2*g*h+0-g**2)*(h-j)'),('dy','j*(j**2-2*g*j+0-g**2)*(j-h)'),
 ('vx','h*(h-j)'),('vy','j*(j-h)'),
 ('fc','w*mx*my+ca*dx*my+cb*dy*mx'),
 ('fl','w*(ux*my+mx*uy)+ca*(vx*my+dx*uy)+cb*(vy*mx+dy*ux)'),
 ('fq','w*ux*uy+ca*vx*uy+cb*vy*ux')]
rootns='RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart'
pre=lambda imports:'module\n\n'+''.join('public import RKCert.ReviewedNative.'+v+'\n' for v in imports)+'\n@[expose] public section\n'
def index(i):return '(.m %d)'%i if i<5 else ['.y0','.y1'][i-5]
def sem_expr(q):
 if isinstance(q,ast.Name):return q.id+' I'
 if isinstance(q,ast.Constant):return str(q.value)
 op={ast.Add:'+',ast.Sub:'-',ast.Mult:'*',ast.Pow:'^'}[type(q.op)]
 return '('+sem_expr(q.left)+op+sem_expr(q.right)+')'
T=lambda s:ast.parse(s,mode='eval').body
body=pre(['SDIRK8DonorGateChart'])+'namespace '+rootns+'.Program\nopen TwoSiteSquare\nvariable {K : Type*} [CommRing K]\n\n'
for i in near:
 f='I.'+i if i in ['g','h','j'] else 'I.T.m '+i[1] if i.startswith('m') else 'I.T.'+i
 body+='def '+i+' (I : Data K) : K:='+f+'\n'
for name,formula in ops:body+='def '+name+' (I : Data K) : K:='+sem_expr(T(formula))+'\n'
for pn,cn in [('c0','fc'),('c1','fl'),('c2','fq')]:
 body+=f'\ntheorem {cn}_true (I : Data K) : (pencil I.T I.g I.h I.j).{pn}={cn} I:=rfl\n'
put('SDIRK8DonorGateProgram',body+'\nend '+rootns+'.Program')
class F:
 def __init__(self,n,a,b,ab,bb,s):
  self.n,self.a,self.b,self.ab,self.bb,self.s=int(n),Q(a),Q(b),int(ab),int(bb),s
 def __add__(x,y):
  return F(x.n*y.n,x.a*y.n+y.a*x.n,x.b*y.n+y.b*x.n,x.ab*y.n+y.ab*x.n,x.bb*y.n+y.bb*x.n,'(plus '+x.s+' '+y.s+')')
 def __sub__(x,y):
  w=x+y;return F(w.n,x.a*y.n-y.a*x.n,x.b*y.n-y.b*x.n,w.ab,w.bb,'(minus '+x.s+' '+y.s+')')
 def __mul__(x,y):
  n,s,p=laws
  return F(n*x.n*y.n,n*x.a*y.a+p*x.b*y.b,n*(x.a*y.b+x.b*y.a)+s*x.b*y.b,
    n*x.ab*y.ab+norm(p)*x.bb*y.bb,n*(x.ab*y.bb+x.bb*y.ab)+norm(s)*x.bb*y.bb,'(prod lawC '+x.s+' '+y.s+')')
 def sc(x,k):
  return F(x.n,k*x.a,k*x.b,abs(k)*x.ab,abs(k)*x.bb,'(smul '+str(k)+' '+x.s+')')
 def __pow__(x,n):
  assert 2<=n<=4
  v=x*x if n==2 else x*x*x if n==3 else (x*x)*(x*x);v.s='(pw lawC '+x.s+' '+str(n)+')';return v
 def named(x,name):return F(x.n,x.a,x.b,x.ab,x.bb,name)
 def value(x):return E(x.a/x.n,x.b/x.n)
def lf(n,a,b,s):
 a,b=Q(a),Q(b);return F(n,a,b,norm(a),norm(b),s)
def constant(i):return lf(1,i,0,'(castP ['+str(i)+'])')
def rep(v,name):
 n=math.lcm(int(v.a.denom()),int(v.b.denom()));aa=v.a*n;bb=v.b*n
 return lf(n,aa,bb,name),f'def {name} : Form:=atom {n-1} {zlist(aa)} {zlist(bb)}\n'
def interpret(q,env):
 if isinstance(q,ast.Name):return env[q.id]
 if isinstance(q,ast.Constant):return constant(q.value)
 if isinstance(q.op,ast.Pow):return interpret(q.left,env)**q.right.value
 if isinstance(q.op,ast.Mult) and isinstance(q.left,ast.Constant):return interpret(q.right,env).sc(q.left.value)
 x,y=interpret(q.left,env),interpret(q.right,env)
 if isinstance(q.op,ast.Mult):return x*y
 if isinstance(q.op,ast.Add):return x+y
 return x-y
for d in (7,28):
 E,gg,xx,yy=old.phase(repo,d);mod=Q(factors['d'+str(d)])
 if d==7:
  sh,sd=fieldSource(d,'shift7');pr,pd=fieldSource(d,'product7');laws=pd,pd+2*sh,pr-2*sh
  X=lf(1,0,1,'(X cs)');Y=(X-lf(sd,sh,0,'shift')).named('(Y cs)')
 else:
  cp,cd=fieldSource(d,'clock28');laws=1,Q(0),Q(0)
  X=lf(cd,cp,0,'(X cs)');Y=(constant(1)-X).named('(Y cs)')
 for rev in (False,True):
  r='true' if rev else 'false';nm=f'D{d}'+('R' if rev else 'F');prefix='SDIRK8DonorFit'+nm
  ns=rootns+'.'+nm;case='.seven' if d==7 else '.twentyEight'
  start='namespace '+ns+'\nopen QuadraticPackedRead IntegerPolyRootReplay AffineJet TwoSiteSquare\n'
  aliases=f'abbrev cs : Case:={case}\nabbrev rr : Bool:={r}\nabbrev lawC : Law:=law cs\n'
  target=f'chart cs rr g z'
  unit=constant(1);G=lf(1,Q([0,1]),0,'G');H=((unit-G-Y) if rev else X-G).named('(H cs rr)')
  half=lf(2,1,0,'half');J=(half*H.sc(3)).named('(J cs rr)')
  kn=X if rev else Y;P0,P1=jet(rev,0),jet(rev,1);raw={'g':G,'h':H,'j':J}
  for ix,nam in enumerate(near[3:]):
   va=lf(1,P0[ix],0,'va');vb=lf(1,P1[ix],0,'vb')
   x=(unit-kn)*va+kn*vb
   raw[nam]=x.named('(moment cs rr '+index(ix)+')')
  env={};vals={};tail=[];checks=[];bounds=[];shards=[];datas=[];semproofs=[]
  def attach(nm,raw,semantic,base):
   nonlocal_dummy=None
   opt=raw.value();out,decl=rep(opt,'v_'+nm);env[nm]=out;vals[nm]=opt;datas.append(decl)
   q=raw-out;bits=slots=1
   for pp,normbound in ((q.a,q.ab),(q.b,q.bb)):
    quo,rem=divmod(pp,mod);assert not rem and quo.denom()==1
    bits=max(bits,(normbound+norm(mod)*norm(quo)).bit_length()+1);slots=max(slots,quo.degree()+1)
   bounds.append((bits,slots))
   expr=raw.s
   high='set_option exponentiation.threshold 1024 in\n' if bits>256 else ''
   checks.append(f'def r_{nm} : Form:={expr}\n{high}set_option maxRecDepth 8192 in\nset_option maxHeartbeats 8000000 in\ntheorem ck_{nm} : check (poly cs) {bits} {slots} r_{nm} v_{nm}=true:=by decide\n')
   if semantic:
    proof=f'theorem h_{nm} '+'{K : Type*} [Field K] [CharZero K] (g z : K) (p : Point cs g z) :\n'+f'    val v_{nm} g z=Program.{nm} ({target}) := by\n  have e:=reflect_eq _ _ _ g z p.base ck_{nm}\n'
    if base:
     proof+='  exact e.symm.trans '+base+'\n'
    else:
     names=sorted({i.id for i in ast.walk(T(dict(ops)[nm])) if isinstance(i,ast.Name)})
     simps=['r_'+nm,'Program.'+nm,'plus_val','minus_val','prod_val _ _ _ _ _ p.upper','smul_val','pw_val _ _ 2 _ _ p.upper','pw_val _ _ 3 _ _ p.upper','pw_val _ _ 4 _ _ p.upper','int_val','Int.cast_ofNat','Int.cast_zero','Int.cast_one']+['h_'+n+' g z p' for n in names]
     proof+='  simpa only ['+','.join(simps)+'] using e.symm\n'
    semproofs.append(proof)
   return opt
  for ix,n in enumerate(near):
   base=('(g_val g z)' if n=='g' else '(h_val cs rr g z)' if n=='h' else '(j_val cs rr g z p)' if n=='j' else '(moment_val cs rr g z p '+index(ix-3)+')')
   attach(n,raw[n],True,base)
  for n,formula in ops:attach(n,interpret(T(formula),env),True,None)
  assert vals['fc']==0
  root=-vals['fl']/vals['fq'];assert root==old.bank(E,gg,xx,yy,rev)
  for label,v in [('root',root),('rinv',root.inv()),('qinv',vals['fq'].inv())]:
   env[label],txt=rep(v,'v_'+label);datas.append(txt)
  attach('rootpaid',env['fl']+env['root']*env['fq'],False,None)
  attach('rootunit',env['root']*env['rinv'],False,None)
  attach('qqunit',env['fq']*env['qinv'],False,None)
  assert vals['rootpaid']==0 and vals['rootunit']==1 and vals['qqunit']==1
  put(prefix+'Data',pre(['SDIRK8DonorFormHelpers','SDIRK8DonorGateProgram'])+start+aliases+'\n'+'\n'.join(datas)+'\nend '+ns)
  indices=list(near)+[n for n,_ in ops]+['rootpaid','rootunit','qqunit']
  last=prefix+'Data'
  for page,at in enumerate(range(0,len(checks),4)):
   name=prefix+'Page%02d'%page
   items=''.join(checks[i]+(semproofs[i] if i<len(semproofs) else '')+'\n' for i in range(at,min(at+4,len(checks))))
   put(name,pre([last])+start+items+'end '+ns);last=name
  end='''theorem fit {K : Type*} [Field K] [CharZero K] (g z : K) (p : Point cs g z) :
    let I:=chart cs rr g z
    Fit (pencil I.T I.g I.h I.j) (val v_root g z) := by
  let I:=chart cs rr g z
  change Fit (pencil I.T I.g I.h I.j) _
  have l:=h_fl g z p
  have h:=h_fq g z p
  have rel:=reflect_eq _ _ _ g z p.base ck_rootpaid
  have q:=reflect_eq _ _ _ g z p.base ck_qqunit
  have m:=reflect_eq _ _ _ g z p.base ck_rootunit
  have c : val v_fc g z=0:=by simp [v_fc,atom,val,Packing.read,eval]
  have r0 : val v_rootpaid g z=0:=by simp [v_rootpaid,atom,val,Packing.read,eval]
  have u : val v_rootunit g z=1:=by simp [v_rootunit,atom,val,Packing.read,eval]
  have v : val v_qqunit g z=1:=by simp [v_qqunit,atom,val,Packing.read,eval]
  simp only [r_rootpaid,plus_val,prod_val _ _ _ _ _ p.upper,r0,l,h] at rel
  simp only [r_qqunit,prod_val _ _ _ _ _ p.upper,v] at q
  simp only [r_rootunit,prod_val _ _ _ _ _ p.upper,u] at m
  refine ⟨(Program.fc_true I).trans ((h_fc g z p).symm.trans c),?_,?_,?_⟩
  · rw [Program.fq_true,←h]
    intro e
    rw [e,zero_mul] at q
    exact zero_ne_one q
  · rw [Program.fl_true,Program.fq_true]
    exact rel
  · intro e
    rw [e,zero_mul] at m
    exact zero_ne_one m
'''
  put(prefix,pre([last])+start+end+'\nend '+ns)
  print(nm,'outputs',len(datas),'binary checks',len(checks),'max radix bits / decoded slots',max(b for b,k in bounds),max(k for b,k in bounds),'nonzero calibrated donor',*root.print())
