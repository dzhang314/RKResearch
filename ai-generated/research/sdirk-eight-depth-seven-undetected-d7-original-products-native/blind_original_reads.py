"""Certify the original squared, mask and W/Y jet evaluations at a full phase."""
import argparse,gzip,hashlib,json,sys,re
from pathlib import Path
from blind_model_polynomials import read_symbols,prepare
def context(repo,d,src):
 pkg=repo/'ai-generated/research/sdirk-eight-depth-seven-d7-signed-zero-four-moments-native';sys.path.insert(0,str(pkg))
 from four_field_circuit import Context,Q
 c=Context(repo,d,True,src)
 witness=repo/'ai-generated/research/sdirk-eight-depth-seven-undetected-two-donor-products/original-witness.json.gz'
 raw=gzip.decompress(witness.read_bytes());assert hashlib.sha256(raw).hexdigest()=='8745c7d48ab83519d7322b6ded4b46fd78424220feb8eb25a7d611df3832ae94'
 row=next(r for r in json.loads(raw) if r['d']==d)
 return c,row,lambda a:c.E(Q(a[1])/a[0],Q(a[2])/a[0])
def compact_pay(c):
 old=c.pay
 def pay(n,x,y=None,sem=None,semantic_proof=None):
  ans=old(n,x,y,sem,semantic_proof)
  if semantic_proof:
   text=c.items[-1];k=text.index('  simp only [');j=text.index('] at v',k)
   w=text[k+2:j]+',Nat.reduceAdd,Nat.cast_ofNat]'
   text=text[:k]+f'  have e : val {ans.raw} g z={x.sem} := by\n    '+w.replace('simp only','simpa only')+' using v\n'+text[j+7:].replace('exact v.trans','exact e.trans')
   text=text.replace('=s_'+n+' g z := by','=('+sem+') := by')
   names=' '.join(k if re.search(r'\b'+k+r'\b',sem) else '_'+k for k in ['g','z'])
   text=text.replace('def s_'+n+' (g z : K)','def s_'+n+' ('+names+' : K)')
   c.items[-1]=text
   ans=c.atom(ans.raw,ans.n,ans.a,ans.b,sem,('h_'+n+' g z p',))
  return ans
 c.pay=pay
def gen(repo,d,out):
 C,row,de=context(repo,d,repo/'ai-generated/lean/RKCert/ReviewedNative')
 compact_pay(C);C.ns=f'BlindReads{d}';C.prefix=f'SDIRK8BlindReads{d}'
 dirs=read_symbols()
 C.imports=['GradedFourMomentScalarHelpers',f'SDIRK8DonorFitD{d}R']+['SDIRK8BlindModel'+suffix for suffix,vals in dirs]
 def rat(n):
  return C.atom(f'(atom {n-1} [1] [])',n,1,0,'(1/'+str(n)+')',(f'exact_frac {n-1} g z',))
 def stored(k,a):return C.stored(k,de(a))
 g=C.ext('G',C.gval,'g',('g_val g z',));x=C.ext('(X cs)',C.xval);y=C.ext('(DonorChart.Y cs)',C.yval)
 X=x.sem;Y=y.sem;model=lambda n:f'(BlindProducts.Models.f{n} g {X})'
 B=lambda name:'BlindProducts.'+name
 at=lambda name:f'({B(name)} g {X})'
 v={}
 for _,vals in dirs:
  for n,e,_,_ in vals:
   s=prepare(e,g,x,C.integer,lambda a,b:a+b,lambda a,b:a*b,rat)
   v[n]=C.pay(n,s,sem=model(n),semantic_proof='rfl')
 ig=stored('ivg',row['ig']);C.pay('inverseUnit',g*ig,C.integer(1))
 C.items.append('''theorem inv_true (g z : K) (p : Point cs g z) : val ivg g z=g⁻¹ := by
  have h : g*val ivg g z=1:=(h_inverseUnit g z p).symm.trans (one_atom g z)
  apply mul_left_cancel₀ (unit_of_prod h)
  rw [h,mul_inv_cancel₀ (unit_of_prod h)]
''')
 ig=C.ext('ivg',de(row['ig']),'(g⁻¹)',('inv_true g z p',));ipts=[C.integer(1),ig]
 for k in range(2,5):
  ipts.append(C.pay('ip'+str(k),ipts[-1]*ig,sem=f'((g⁻¹)^{k})',semantic_proof='ring'))
 def fixedread(n,num,archiveN,ename):
  origin=C.inherited(True,n,'(Program.'+n+' (chart cs true g z))',(f'D{d}R.h_{n} g z p',))
  sem=f'({B(ename)} g {X}'+(f' {num})' if ename=='Wread' else ')')
  C.pay(n,origin*ipts[num],stored('sample_'+n,archiveN),sem,semantic_proof=f'change (Program.{n} (chart cs true g z))*_=Program.{n} (chart cs true g z)/g^{num}; simp [div_eq_mul_inv]')
 for k,z in enumerate(row['M']):fixedread('m'+str(k),k,z,'Wread')
 for k,z in enumerate(row['Y']):fixedread('y'+str(k),k+2,z,'Yr'+str(k))
 for k in range(5):
  L=[ipts[m+2]*v['M'+str(m)+str(k)] for m in range(3)]
  e=(ipts[k] if k%2==0 else -ipts[k])*(L[2]+(-L[1]).scale(2)+(-L[0]))
  eqs=','.join('BlindProducts.Models.eqM'+str(m)+str(k) for m in range(3))
  C.pay('mask'+str(k),e,stored('sample_v'+str(k),row['V'][k]),f'({B("VR")} g {X} {k})',
    semantic_proof=f'simp only [BlindProducts.VR,BlindProducts.Vread,BlindProducts.Vterm,{eqs}]; ring')
 for k in range(2):
  c,e=v['C0'],v['C1'];scale=ipts[k] if k==0 else -ipts[k]
  q0,q1,q2=[v['Q'+i+str(k)] for i in ['00','01','11']]
  ww=scale*(c.pow2()*q0+(-(c*e*q1)).scale(2)+e.pow2()*q2)
  eqs=','.join('BlindProducts.Models.eq'+i+' g '+X for i in ['C0','C1','Q00'+str(k),'Q01'+str(k),'Q11'+str(k)])
  C.pay('square'+str(k),ww,stored('sample_sq'+str(k),row['square'][k]),f'({B("Ksquare")} g {X} {k})',
    semantic_proof=f'simp only [BlindProducts.Ksquare,ShiftedProbes.squareTrace,{eqs}]; ring')
 C.sems.append(('Semantics','''/-- All five paid/reference ordinates and both unnormalized ordinary-tree squares. -/
theorem square_pair (g z : K) (p : Point cs g z) :
    val sample_sq0 g z=BlindProducts.Ksquare g (val (X cs) g z) 0 ∧
    val sample_sq1 g z=BlindProducts.Ksquare g (val (X cs) g z) 1 :=
  ⟨h_square0 g z p,h_square1 g z p⟩
'''))
 last=C.emit(out,per=2);print(d,len(C.decls),'original moment elements,',len(C.stats),'signed checks,',max(C.stats),last)
if __name__=='__main__':
 a=argparse.ArgumentParser();a.add_argument('--repo',type=Path,required=True);a.add_argument('--degree',type=int,choices=(7,28),required=True);a.add_argument('--emit',type=Path,required=True);ar=a.parse_args();gen(ar.repo,ar.degree,ar.emit)
