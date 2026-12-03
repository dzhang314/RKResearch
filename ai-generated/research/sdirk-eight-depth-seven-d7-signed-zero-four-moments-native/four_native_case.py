"""Emit the CasePaid adapter's exact contact, interpolation, quadrature and final physical case."""
from four_field_circuit import *
import argparse
def dr(q):return 'val '+q.raw+' g z'
def linlist(q):return '['+','.join(map(dr,q))+']'
def trip(q):return '⟨'+','.join(map(dr,q))+'⟩'
def slots(k):return 'have hcases : '+(' ∨ '.join(f'k={j}' for j in range(k)))+':=by omega\n    rcases hcases with '+('|'.join('rfl' for _ in range(k)))+'\n'
def exact_one(k,r=True):
 return '(h_'+k+' g z p).symm.trans ('+('one_atom' if r else 'zero_atom')+' g z)'
def zero(n):return exact_one(n,False)
def rawsum(xs,o):
 t=o
 for q in reversed(xs):t=q+t
 return t
class Case:
 def __init__(self,C,row,de):
  self.C=C;self.row=row;self.de=de;self.cns=C.ns+'Core';self.core=C.prefix+'CoreMinors';C.ns+='Pay';C.prefix+='Pay';C.imports=['GradedFourMomentScalarHelpers',self.core]
  self.O=C.integer(0);self.U=C.integer(1);self.pre='';self.payload=''
  # A small positive rational has its actual field interpretation in the statement of each sum.
  self.baseRat=lambda n:C.atom('(atom '+str(n)+' [1] [])',n+1,1,0,'(1/(('+str(n)+'+1:ℕ):K))',('exact_frac '+str(n)+' g z',))
  self.P=[C.stored('p'+str(i),de(q)) for i,q in enumerate(row['hull'][:-1])]
  self.F=[C.stored('e'+str(i),de(q)) for i,q in enumerate(row['E'])]
  self.R=[C.stored('r'+str(i),de(q)) for i,q in enumerate(row['R'])]
  assert len(self.P)==10 and len(self.F)==len(self.R)==10
  self.pre+='def Q (g z : K) : MomentWindow.Bank K:=⟨'+','.join(linlist(u) for u in (self.P,self.F,self.R))+'⟩\n'
  self.rows=[[[C.ext(self.cns+f'.n_{k}{i}{j}',de(e)) for j,e in enumerate(pair)] for i,pair in enumerate(line)] for k,line in enumerate(row['rows'])]
  self.side=[];self.score=[];self.invs=[]
  for rev in [False,True]:
   r='true' if rev else 'false';c='b' if rev else 'f';t=f'(chart cs {r} g z)';pr=f'D{C.d}'+('R' if rev else 'F')
   d={}
   for k in ['g','h','j','m0','m1','m2','m3','m4','y0','y1']:
    d[k]=C.inherited(rev,k,'(Program.'+k+' '+t+')',(pr+'.h_'+k+' g z p',))
   d['B']=self.O if rev and C.zr else C.inherited(rev,'root')
   self.side.append(d)
   vals=[de(q) for q in row['late' if rev else 'early']]
   score=[d['g'].pow2(),d['B']]+[C.stored(c+'q'+str(i),vals[i]) for i in (2,3)]
   assert [e.value() for e in score]==vals
   self.score.append(score)
   self.invs.append([C.stored(c+'inv'+str(i),de(q)) for i,q in enumerate(row['ni' if rev else 'mi'])])
   self.pre+=f'def {c}Score (g z : K) : Score K:=⟨g^2,'+(('0' if rev and C.zr else dr(d['B'])))+','+dr(score[2])+','+dr(score[3])+'⟩\n'
 def contact(self):
  for rev,d in enumerate(self.side):
   C=self.C;c='b' if rev else 'f';r='true' if rev else 'false';t=f'(chart cs {r} g z)';g=d['g'];B=d['B']
   q=self.score[rev];iv=self.invs[rev];m=[d['m'+str(i)] for i in range(5)];u,v=d['y0'],d['y1']
   for k in range(2):
    h,j=[d['h'],d['j']][::1 if k==0 else -1];tag=c+str(k)
    M=m[4]-(2*g+j)*m[3]+(2*g*j+B-g.pow2())*m[2]-(B-g.pow2())*j*m[1]
    coeff=C.pay(tag+'mass',(h-j)*M)
    contact=h*(h.pow2()-2*g*h+B-g.pow2())*(h-j)
    Q=coeff*(g.pow2()+2*g*h-h.pow2())+2*contact*(v-j*u)
    C.pay(tag+'unit',coeff*iv[k],self.U)
    C.pay(tag+'fit',coeff*q[2+k]-Q,self.O)
   beta='0' if rev and C.zr else dr(B)
   text=f'theorem {c}Paid (g z : K) (p : Point cs g z) : PaidScores {t}.T g ({beta}) {t}.h {t}.j ({c}Score g z) := by\n  refine ⟨rfl,rfl,?_,?_,?_,?_⟩\n'
   for k in range(2):
    tag=c+str(k)
    text+=f'  · apply unit_of_prod (v:={dr(iv[k])})\n    change s_{tag}unit g z=1\n    exact {exact_one(tag+"unit")}\n'
    text+=f'  · apply sub_eq_zero.mp\n    change s_{tag}fit g z=0\n    exact {zero(tag+"fit")}\n'
   self.payload+=text+'\n'
 def quadrature(self):
  C=self.C;O=self.O;U=self.U;W=[[O,O,self.baseRat(j)] for j in range(8)]+[[U,O,O],[O,U,O]]
  for k in range(3):
   q=[]
   for j in range(3):
    term=rawsum([v*W[k+i][j] for i,v in enumerate(self.P)],O)
    val=C.stored('w'+str(10+k)+str(j),-term.value())
    C.pay(f'win{k}{j}',-term,val);q.append(val)
   W.append(q)
  self.pre+='def W (g z : K) : ℕ→Triple K\n'
  for i,t in enumerate(W):
   vv=trip(t) if i>=10 else ('⟨1,0,0⟩' if i==8 else '⟨0,1,0⟩' if i==9 else '⟨0,0,1/(('+str(i)+'+1:ℕ):K)⟩')
   self.pre+=f'  | {i}=>{vv}\n'
  self.pre+='  | _=>⟨0,0,0⟩\n'
  self.pre+=f'def M (g z : K) : FourRows K:=⟨W g z,{self.cns}.opening g z,{self.cns}.closing g z⟩\n'
  for k in range(4):
   for j in range(3):
    for a,poly in enumerate([self.F,self.R]):
     C.pay(f'mix{k}{j}{a}',rawsum([v*W[k+i][j] for i,v in enumerate(poly)],O),self.rows[k][j][a])
  tx='theorem paid_rows (g z : K) (p : Point cs g z) : Calibrated (Q g z) (M g z):=by\n  refine ⟨rfl,Nat.le_refl 10,Nat.le_refl 10,?_,rfl,rfl,?_,?_,?_⟩\n  · intro k sm\n    '+slots(8)+'    all_goals rfl\n'
  for v,n in enumerate([3,4,4]):
   tx+='  · intro k sm\n    '+slots(n)
   for k in range(n):
    tx+='    · apply triple_eq\n'
    for j in range(3):
     if v==0:tx+=f'      · exact (h_win{k}{j} g z p).trans (neg_one_mul _)\n'
     else:tx+=f'      · exact h_mix{k}{j}{v-1} g z p\n'
  self.payload+=tx+'\n'
 def finish(self,folder):
  self.C.prelude=self.pre
  self.C.sems.append(('Specialized',self.payload))
  nm=self.C.emit(folder,per=4);print(nm,len(self.C.decls),'representatives,',len(self.C.items),'original checks, max',max(self.C.stats),flush=True)
if __name__=='__main__':
 ap=argparse.ArgumentParser();ap.add_argument('--repo',type=Path,required=True);ap.add_argument('--sources',type=Path);ap.add_argument('--emit',type=Path,required=True);ap.add_argument('--degree',type=int,required=True);ap.add_argument('--zero',type=int,choices=[0,1],required=True);a=ap.parse_args()
 C,row,de=archive(a.repo,a.sources or a.repo/'ai-generated/lean/RKCert/ReviewedNative',a.degree,bool(a.zero));M=Case(C,row,de);M.contact();M.quadrature();M.finish(a.emit)
