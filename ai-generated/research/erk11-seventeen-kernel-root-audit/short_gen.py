import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from generated_lean import write_generated

from pathlib import Path
import sys
from trace_numeric import trace
from make_program import ops2,consts,out,arr,it,ROOT
B=192;RB=90;W=24;d=ROOT/'short';d.mkdir(exist_ok=True);R,cen,M=trace(B,RB)
def put(s,p):write_generated(p, s)
def intl(v):return arr(map(it,v))
cn=[f'def shortCenter : Array Int := {intl(cen)}','def shortM : Array (Array Int) := '+arr(intl(rr)for rr in M),'def shortQ : Array (Int × Nat) := '+arr('('+it(a)+', '+str(b)+')'for a,b in consts),'def shortOut : Array Nat := '+arr(out)]
packed=[(k*16384+l)*16384+r for k,l,r in ops2]
for j in range(0,len(packed),W):cn.append(f'def ops{j//W} : Array Nat := '+arr(packed[j:j+W]))
cn.append('def opcode (i : Nat) : Nat := match i/'+str(W)+' with')
cn+=[f' | {j//W} => ops{j//W}[i%{W}]!' for j in range(0,len(packed),W)]+[' | _ => 0']
put('import Init\nnamespace ERKShort\n'+'\n'.join(cn)+'\nend ERKShort\n',d/'ShortProgram.lean')
pages=[]
for j in range(0,len(R),W):
 name=f'ShortData{j//W:02}';pages.append(name);ts=['import Init','namespace ERKShort',f'def tab{j//W} : Nat → Array Int']
 for i,(p,b,g)in enumerate(R[j:j+W]):
  v=[q for u in [p,b]+g for q in [u.l,u.h]]
  ts.append(f' | {i} => '+intl(v))
 ts+=[' | _ => #[]','end ERKShort',''];put('\n'.join(ts),d/(name+'.lean'))
ld=['import '+p for p in pages]+['namespace ERKShort',f'def lookup (i : Nat) : Array Int := match i/{W} with']+[f' | {i} => tab{i} (i%{W})'for i in range(len(pages))]+[' | _ => #[]','end ERKShort',''];put('\n'.join(ld),d/'ShortData.lean')
p=ROOT/'Audit.lean';t=p.read_text();start=t.index('structure Box where');end=t.index('def eval (atBox')
core=t[start:end].replace('deriving Inhabited, Repr','deriving Inhabited, Repr, DecidableEq').replace('center[i]!','shortCenter[i]!')
q=['import ShortData','import ShortProgram','namespace ERKShort','def U : Int := (2:Nat)^192','def rad : Int := (2:Nat)^102',core,'''structure Item where
  pt : Box
  jb : Jet
deriving Inhabited,DecidableEq
def logged (i : Nat) : Item :=
  let a:=lookup i
  let get (j : Nat) : Box := ⟨a[2*j]!,a[2*j+1]!⟩
  ⟨get 0,⟨get 1,indices.map fun j => get (j+2)⟩⟩
def line (i : Nat) : Option Item := do
  let cmd:=opcode i
  let f:=cmd/(16384*16384); let l:=cmd/16384%16384; let r:=cmd%16384
  match f with
  | 0 => do
    guard (l<shortQ.size)
    let (n,d):=shortQ[l]!
    guard (0<d)
    let x:=Box.literal n d
    pure ⟨x,undiff x⟩
  | 1 => do
    guard (l<8); pure ⟨Box.point shortCenter[l]!,variableJ l true⟩
  | 2 => do
    guard (l<i && r<i)
    let a:=logged l;let b:=logged r
    pure ⟨a.pt.add b.pt,a.jb.add b.jb⟩
  | 3 => do
    guard (l<i)
    let a:=logged l;pure ⟨a.pt.neg,a.jb.neg⟩
  | 4 => do
    guard (l<i && r<i)
    let a:=logged l;let b:=logged r
    pure ⟨a.pt.mul b.pt,a.jb.mul b.jb⟩
  | 5 => do
    guard (l<i)
    let a:=logged l;let v←a.pt.inv?;let w←a.jb.inv?;pure ⟨v,w⟩
  | _ => none
def lineOK (i : Nat) := decide (line i = some (logged i))
def pageOK (a n : Nat) := (List.range n).all (fun j => lineOK (a+j))
def dot8 (f : Nat → Box) : Box := indices.foldl (fun acc j => acc.add (f j)) zeroB
def off (i : Nat) := (dot8 (fun j => (Box.point shortM[i]![j]!).mul (logged shortOut[j]!).pt)).mag
def entry (i j : Nat) :=
  let q:=dot8 (fun h => (Box.point shortM[i]![h]!).mul ((logged shortOut[h]!).jb.d[j]!))
  ((if i=j then oneB else zeroB).sub q).mag
def lip (i : Nat) := (List.range 8).foldl (fun a j => a+entry i j) 0
end ERKShort
'''];put('\n'.join(q),d/'ShortKernelBase.lean')
for j in range(0,len(R),W):
 n=min(W,len(R)-j);l=['import ShortKernelBase','namespace ERKShort','set_option maxRecDepth 50000','set_option maxHeartbeats 0',f'theorem page{j//W:02} : pageOK {j} {n} = true := by decide +kernel','end ERKShort',''];put('\n'.join(l),d/f'ShortChecked{j//W:02}.lean')
print('trace',len(R),len(pages),'data pages; bytes',sum(p.stat().st_size for p in d.glob('ShortData*.lean')),flush=True)
