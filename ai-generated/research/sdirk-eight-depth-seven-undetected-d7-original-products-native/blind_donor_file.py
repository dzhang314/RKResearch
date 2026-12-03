"""Evaluate the physical file without discarding any original donor/fixed collision."""
import argparse
from pathlib import Path
from blind_original_reads import context,compact_pay
def generate(repo,d,out):
 C,row,de=context(repo,d,repo/'ai-generated/lean/RKCert/ReviewedNative');compact_pay(C)
 C.ns=f'BlindFile{d}';C.prefix=f'SDIRK8BlindFile{d}';rd=f'BlindReads{d}';bz=f'BlindBez{d}'
 C.imports=[f'SDIRK8{rd}Semantics',f'SDIRK8{bz}NoCommon','SDIRK8BlindOriginalGrid','SDIRK8BlindOriginalAdapter']
 B='BlindProducts.';F='FiveCardinal.';DG=B+'DonorGrid.';i=C.integer
 def S(n,a):return C.stored(n,de(a))
 def q(x):return '(val '+x.raw+' g z)'
 def pr(n,src,sem,y=None,how='rfl'):
  return C.pay(n,src,y,sem,semantic_proof=how)
 def one(n,a,sem=None):
  h=C.pay(n,a,i(1)) if sem is None else pr(n,a,sem,i(1))
  sm=sem or a.sem
  C.items[-1]+=f'\ntheorem e_{n} (g z : K) (p : Point cs g z) : {sm}=1 :=\n  (h_{n} g z p).symm.trans (one_atom g z)\n'
 zero=i(0);onev=i(1);g=C.ext('G',C.gval,'g',('g_val g z',));x=C.ext('(X cs)',C.xval);y=C.ext('(DonorChart.Y cs)',C.yval)
 ig=C.ext(rd+'.ivg',de(row['ig']),'(g⁻¹)',(rd+'.inv_true g z p',))
 half=C.atom('(atom 1 [1] [])',2,1,0,'(1/2)',('exact_frac 1 g z',))
 fx=x.sem;fy=y.sem;ft='(file g z)';arg=f'{ft} g {fx} {fy}';site=['FiveCardinal.Site.zero','FiveCardinal.Site.first','FiveCardinal.Site.second']
 def truefn(name,archive,ident,own,k):
  return C.ext(rd+'.sample_'+ident,de(archive),f'({B}{name} g {fx}'+(f' {k})' if k is not None else ')'),(f'{rd}.h_{own} g z p',))
 W=[truefn('Wread',e,f'm{k}',f'm{k}',k) for k,e in enumerate(row['M'])]
 V=[truefn('VR',e,f'v{k}',f'mask{k}',k) for k,e in enumerate(row['V'])]
 Q=[truefn('Ksquare',e,f'sq{k}',f'square{k}',k) for k,e in enumerate(row['square'])]
 Y=[truefn(f'Yr{k}',e,f'y{k}',f'y{k}',None) for k,e in enumerate(row['Y'])]
 rho=[S('rho'+str(j),v) for j,v in enumerate(row['rho'])]
 eps=[S('eps'+str(j),v) for j,v in enumerate(row['eps'])]
 rat=[S('ratio'+str(j),v) for j,v in enumerate(row['ratio'])]
 ri=[S('ri'+str(j),v) for j,v in enumerate(row['ratioInv'])]
 di=[S('di'+str(j),v) for j,v in enumerate(row['denInv'])]
 inv=[S('iu'+str(j),v) for j,v in enumerate(row['inverses'])]
 def sl(t):return '(fun | .zero=>'+q(t[0])+' | .first=>'+q(t[1])+' | .second=>'+q(t[2])+')'
 C.prelude='def file (g z : K) : BlindProducts.ProductFile K :=\n  ⟨'+','.join([q(v) for v in rho+eps]+[sl(v) for v in (rat,ri,di)])+'⟩\n'
 X=pr('xr',(onev-g-y)*ig,f'({B}Xrear g {fy})',S('fixed1',row['fixed'][1]),'simp [BlindProducts.Xrear,div_eq_mul_inv]')
 Z=pr('zr',(X.scale(3))*half,f'({B}Zrear g {fy})',S('fixed2',row['fixed'][2]),'simp [BlindProducts.Zrear,div_eq_mul_inv]')
 fixed=[zero,X,Z];xx,zz=X.sem,Z.sem
 for k,a,b in [('xunit',X,inv[1]),('zunit',Z,inv[2]),('distinct',Z-X,inv[3]),('runit0',rho[0],inv[4]),('runit1',rho[1],inv[5])]:
  one(k,a*b)
 for j in range(2):
  val=(rho[0]+rho[1]) if j==0 else (X*rho[0]+Z*rho[1])
  C.pay('charge'+str(j),val,Y[j])
  v=pr('cread'+str(j),(-(V[j]+V[j+1].scale(2)-V[j+2]))*half,f'({B}Cread g {fx} {j})',S('cross'+str(j),row['C'][j]),'simp only [BlindProducts.Cread,div_eq_mul_inv]; ring')
  val=(eps[0]+eps[1]) if j==0 else X*eps[0]+Z*eps[1]
  C.pay('crossCharge'+str(j),val,v)
  C.pay('scaleCharge'+str(j),rat[j+1]*rho[j],eps[j])
 def hull(arg,argv):
  h=onev
  for b in reversed(argv):h=(arg-b)*h
  return h
 for j in range(3):
  one('unitRatio'+str(j),rat[j]*ri[j])
  other=[u for k,u in enumerate(fixed) if k!=j]
  sem=f'{q(di[j])}*{F}Fi {xx} {zz} {site[j]} ({F}label {xx} {zz} {site[j]})'
  one('den'+str(j),di[j]*hull(fixed[j],other),sem)
 third=pr('third',(3*x-g)*half,f'({B}zThree g {fx})',how='simp [BlindProducts.zThree,div_eq_mul_inv]')
 hx=pr('hx',(x-g)*ig,f'(({fx}-g)/g)',how='simp [div_eq_mul_inv]')
 hz=pr('hz',(third-g)*ig,f'(({third.sem}-g)/g)',how='simp [div_eq_mul_inv]')
 def Uat(t,n):
  h=pr(n+'h',(onev-g-g*t-g)*ig,f'((1-g-g*{t.sem}-g)/g)',how='simp [div_eq_mul_inv]')
  return pr(n+'u',(h.pow2()-h.scale(2)-onev)*(h-hx)*(h-hz),f'({B}donorU g {fx} {t.sem})')
 rfix=[]
 for j,nd in enumerate(fixed):
  u=Uat(nd,'site'+str(j))
  rfix.append(pr('fixedScale'+str(j),u*ri[j],f'({B}fixedScale {arg} {site[j]})',S('rfix'+str(j),row['rfix'][j])))
 def marks(vals,k,roots):
  if not roots:return vals[k]
  a,*rest=roots
  return marks(vals,k+1,rest)-a*marks(vals,k,rest)
 bank={}
 for key,arr in [('W',W),('V',V)]:
  fun=B+('Wread' if key=='W' else 'VR');w=f'({fun} g {fx})'
  b=[]
  for j in range(3):
   other=[v for v in fixed if v is not fixed[j]]
   b.append([pr(f'{key}{j}b{k}',marks(arr,k,other),f'({DG}fixedBase {w} {xx} {zz} {site[j]} {k})') for k in range(3)])
  dd=[pr(f'{key}d{k}',marks(arr,k,fixed),f'({DG}donorBase {w} {xx} {zz} {k})') for k in range(2)]
  bank[key]=(w,b,dd)
 wf,vf=(bank[key][0] for key in ('W','V'))
 def poly(vals,t):
  h=zero
  for a in reversed(vals):h=a+t*h
  return h
 pa=[C.ext(f'{bz}.a{k}',de(v)) for k,v in enumerate(row['P'])]
 pb=[C.ext(f'{bz}.b{k}',de(v)) for k,v in enumerate(row['reflect'])]
 scA,scB=(f'(SexticDonorBezout.sextic ({bz}.{K} g z)' for K in ('A','B'))
 for n in range(7):
  t=i(n);v=i(2)-t;t0=t.sem;v0=v.sem;fr={};dm={}
  u=Uat(t,'grid'+str(n))
  for key in ['W','V']:
   w,b,bv=bank[key]
   for j in range(3):
    if key=='V' and j not in ([0,1] if n<3 else [1]):continue
    a,c,e=b[j]
    fr[key,j]=pr(f'n{n}{key}fix{j}',(e-v*c)-t*(c-v*a),f'({F}fixedRead {w} {xx} {zz} {t0} {v0} {site[j]})')
   dm[key]=pr(f'n{n}{key}don',bv[1]-v*bv[0],f'({F}donorRead {w} {xx} {zz} {v0})',how='rw [BlindProducts.DonorGrid.donor_from_base]')
  la=pr('lambda'+str(n),rat[1]*fr['W',1]-fr['V',1],f'({F}lambda {wf} {vf} {xx} {zz} {t0} {v0} ({ft}.ratio .first))')
  if n<3:
   y0=pr('oL'+str(n),fr['V',0]+la,f'({DG}openingL {arg} {t0})')
   pr('oR'+str(n),rat[0]*fr['W',0],f'({DG}openingR {arg} {t0})',y0)
  h=t*(t-X)*(t-Z)*(Q[1]-v*Q[0])
  for j in range(3):
   other=[u for k,u in enumerate(fixed) if k!=j]
   h=h+rfix[j]*hull(t,other)*fr['W',j]*di[j]
  h=pr('nH'+str(n),h,f'({F}H {wf} {Q[0].sem} {Q[1].sem} {xx} {zz} {t0} {v0} ({B}fixedScale {arg}) {ft}.denInv)')
  target=pr('sampleRaw'+str(n),h*(dm['V']+la)-u*dm['W'].pow2(),f'({B}rawCheck {arg} {t0})')
  pr('sampleA'+str(n),poly(pa,t),scA+' '+t0+')',target)
  rfl=pr('sampleReflect'+str(n),poly(pa,v),scA+' '+v0+')')
  pr('sampleB'+str(n),poly(pb,t),scB+' '+t0+')',rfl)
 prf='open BlindProducts BlindProducts.DonorGrid\n\n'
 prf+='theorem valid (g z : K) (p : Point cs g z) :\n    BlindProducts.FileValid (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z) := by\n'
 prf+=('  refine ⟨unit_of_prod (e_xunit g z p),unit_of_prod (e_zunit g z p),?_,unit_of_prod (e_runit0 g z p),'
      'unit_of_prod (e_runit1 g z p),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩\n'
      '  · intro h\n    exact unit_of_prod (e_distinct g z p) (sub_eq_zero.mpr h.symm)\n')
 for j in range(2):prf+=f'  · exact ({rd}.h_y{j} g z p).symm.trans (h_charge{j} g z p)\n'
 for j in range(2):prf+=f'  · exact (h_cread{j} g z p).symm.trans (h_crossCharge{j} g z p)\n'
 for j in range(2):prf+=f'  · exact (h_scaleCharge{j} g z p).symm\n'
 for name in ['unitRatio','den']:
  prf+='  · intro i\n    cases i with\n'+''.join(f'    | {a}=>exact e_{name}{j} g z p\n' for j,a in enumerate(['zero','first','second']))
 # Each finite grid is enumerated at definitional numerals: no order/sign on K is used.
 def cases(n,eq):
  return '    intro i\n    fin_cases i\n'+''.join('    · simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using '+eq(j)+'\n' for j in range(n))
 prf+='  · apply opening_all\n'+cases(3,lambda j:f'(h_oL{j} g z p).symm.trans (h_oR{j} g z p)')
 prf+='''\ntheorem closes (g z : K) (p : Point cs g z) : BlindProducts.CaseClosed cs g z := by
  refine ⟨file g z,valid g z p,?_⟩
'''
 prf+=f'  have hraw:=raw_all (file g z) g {fx} {fy} ({bz}.A g z) (by\n'
 prf+=cases(7,lambda j:f'(h_sampleRaw{j} g z p).symm.trans (h_sampleA{j} g z p)').rstrip()+')\n'
 prf+=f'  have href:=reflected_all ({bz}.A g z) ({bz}.B g z) (by\n'+cases(7,lambda j:f'(h_sampleReflect{j} g z p).symm.trans (h_sampleB{j} g z p)').rstrip()+')\n'
 prf+=f'''  intro t a b
  apply {bz}.no_shared_root g z p t
  · exact (hraw t).symm.trans a
  · exact (href t).symm.trans ((hraw (2-t)).symm.trans b)
'''
 C.sems.append(('Closed',prf));last=C.emit(out,per=4);print(d,len(C.decls),'data; exact checked gates',len(C.stats),max(C.stats),last)
if __name__=='__main__':
 a=argparse.ArgumentParser();a.add_argument('--repo',type=Path,required=True);a.add_argument('--emit',type=Path,required=True);a.add_argument('--degree',type=int,choices=(7,28),required=True);ar=a.parse_args();generate(ar.repo,ar.degree,ar.emit)
