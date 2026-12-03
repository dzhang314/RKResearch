"""Verify two orientation interpolation tables on three polynomials without adjoining donor roots."""
from four_native_case import *
def interpolate(C,row,de,folder):
 M=Case(C,row,de);pay=C.ns;mod=C.prefix+'Specialized';C.ns=C.ns[:-3]+'Interp';C.prefix=C.prefix[:-3]+'Interp'
 C.imports=[mod,'GradedLiteralNodePowers'];C.decls={};C.items=[];C.sems=[]
 def oldref(s):return C.ext(pay+'.'+s.raw,s.value())
 P=[oldref(q) for q in M.P]+[M.U];E=[oldref(q) for q in M.F];R=[oldref(q) for q in M.R]
 pols=[P,E,R];ps=[f'(({pay}.Q g z).hull++[1])',f'({pay}.Q g z).front',f'({pay}.Q g z).rear']
 O=M.O;U=M.U;sem=''
 for ix,side in enumerate(M.side):
  rev=bool(ix);c='b' if rev else 'f'; rr='true' if rev else 'false';T=f'(chart cs {rr} g z)'
  score=M.score[ix][:]
  score[0]=C.pay(c+'g2',side['g'].pow2())
  score[2:]=[oldref(t) for t in score[2:]]
  gs=side['g'];B=side['B'];beta='0' if rev and C.zr else dr(B)
  # Each of the six simple clock factors shares its first eleven reduced powers over all three tests.
  xpow=[]
  for j,shift in enumerate([O,side['h'],side['j']]):
   xp=[U];x=C.pay(c+'site'+str(j),U-gs-shift if rev else gs+shift)
   for k in range(10):xp.append(C.pay(f'{c}p{j}_{k+1}',xp[-1]*x))
   xpow.append(xp)
  # Coefficients of X^k mod a monic quadratic: no donor root or discriminant inverse.
  sm=C.pay(c+'sum',2-4*gs if rev else 4*gs)
  tm=C.pay(c+'term',C.integer(-1)+4*gs-2*gs.pow2()-B if rev else C.integer(-2)*gs.pow2()-B)
  u=[U];v=[O]
  for k in range(10):
   first=C.pay(f'{c}u{k+1}',tm*v[-1]);second=C.pay(f'{c}v{k+1}',u[-1]+sm*v[-1])
   u.append(first);v.append(second)
  for ip,pol in enumerate(pols):
   matched=(not rev and ip==1) or (rev and ip==2);expect=score if matched else [O]*4
   nm=c+['Hull','Front','Rear'][ip]
   qs=f'({pay}.{c}Score g z)' if matched else 'blank'
   reads=[]
   for k,q in enumerate([xpow[0],xpow[1],xpow[2],u,v]):
    dst=expect[[0,2,3,1][k]] if k<4 else O
    name=nm+str(k)
    C.pay(name,rawsum([t*q[i] for i,t in enumerate(pol)],O),dst)
    if dst.raw==O.raw:proof='zero_atom g z'
    elif dst.raw==score[0].raw and matched:proof=f'h_{c}g2 g z p'
    else:proof=None
    reads.append(f'(h_{name} g z p).symm'+(f'.trans ({proof})' if proof else ''))
   sem+=f'theorem fit{nm} (g z : K) (p : Point cs g z) : ShapeReads {ps[ip]} {rr} g ({beta}) {T}.h {T}.j {qs} := by\n  refine ⟨?_,?_,?_,?_⟩\n'
   sem+='  · rw [linear_from_node]\n    exact '+reads[0]+'\n'
   sem+='  · rw [quadratic_from_powers]\n    exact Prod.ext ('+reads[3]+') ('+reads[4]+')\n'
   for k in (1,2):sem+='  · rw [linear_from_node]\n    exact '+reads[k]+'\n'
   sem+='\n'
 C.sems.append(('Shapes',sem))
 zr=C.zr;zbool='true' if zr else 'false';core=pay[:-3]+'Core'
 final=f'''theorem actual_case (g z : K) (p : Point cs g z) : CasePaid cs {zbool} g z := by
  let e : Evidence K:=⟨{pay}.Q g z,{pay}.M g z,{pay}.fScore g z,{pay}.bScore g z,{core}.UM g z,{core}.VM g z⟩
  refine ⟨e,⟨{pay}.fPaid g z p,fitfHull g z p,fitfFront g z p,fitfRear g z p⟩,
    ⟨{pay}.bPaid g z p,fitbHull g z p,fitbFront g z p,fitbRear g z p⟩,{pay}.paid_rows g z p,?_⟩
  exact {core}.original_minors g z p ({pay}.W g z)
'''
 C.sems.append(('Case',final));last=C.emit(folder,per=5);print(last,len(C.decls),'representatives,',len(C.items),'checks, max',max(C.stats))
if __name__=='__main__':
 ap=argparse.ArgumentParser();ap.add_argument('--repo',type=Path,required=True);ap.add_argument('--sources',type=Path);ap.add_argument('--emit',type=Path,required=True);ap.add_argument('--degree',type=int,required=True);ap.add_argument('--zero',type=int,choices=[0,1],required=True);a=ap.parse_args()
 C,row,de=archive(a.repo,a.sources or a.repo/'ai-generated/lean/RKCert/ReviewedNative',a.degree,bool(a.zero));interpolate(C,row,de,a.emit)
