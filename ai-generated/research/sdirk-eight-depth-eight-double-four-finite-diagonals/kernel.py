"""Transport the complete 5x5 residue nonmembership witnesses, not only a nonzero bit."""
from certify import R,start,center,actual,faclist
from pathlib import Path
import os
s='''module

public import Init

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

@[expose] public section
namespace RKCert.Portable.SDIRK8DepthEightCenterDefectSquare

def prime : Nat := 1009
def dig (x i : Nat) : Nat := (x/prime^i)%prime
def digits (n : Nat) (f : Nat → Nat) : Nat :=
  ((List.range n).map f).foldr (fun x y => x+prime*y) 0
def add (n x y : Nat) : Nat := digits n (fun j => (dig x j+dig y j)%prime)
def neg (n x : Nat) : Nat := digits n (fun j => (prime-dig x j)%prime)
def scale (n c x : Nat) : Nat := digits n (fun j => (c*dig x j)%prime)
def shift (f : List Nat) (x : Nat) : Nat :=
  let h := dig x (f.length-1)
  digits f.length (fun j => ((if j==0 then 0 else dig x (j-1))+prime^2-h*f[j]!)%prime)
def mul (f : List Nat) (x y : Nat) : Nat :=
  let n := f.length
  (List.range n).foldl (fun z j => add n (shift f z) (scale n (dig y (n-1-j)) x)) 0
structure Rec where
  f : List Nat
  e : Nat
  q0 : Nat
  q1 : Nat
  w : List Nat
  cols : List (List Nat)
def ta (z : Rec) (x y : Nat) : Nat :=
  let n := z.f.length
  let b := prime^n
  add n (x%b) (y%b)+b*add n (x/b) (y/b)
def tm (z : Rec) (x y : Nat) : Nat :=
  let n := z.f.length
  let b := prime^n
  if z.e==1 then mul z.f x y else
    let a := x%b; let c := x/b; let d := y%b; let e := y/b
    let ce := mul z.f c e
    add n (mul z.f a d) (neg n (mul z.f ce z.q0)) +
      b*add n (add n (mul z.f a e) (mul z.f c d)) (neg n (mul z.f ce z.q1))
def check (z : Rec) : Bool :=
  let dots := z.cols.map (fun c => (z.w.zipWith (tm z) c).foldl (ta z) 0)
  z.w.length==5 && z.cols.length==5 && z.cols.all (fun c => c.length==5)
    && (dots.take 4).all (fun x => x==0) && dots[4]! != 0
'''
cases=[]
for df,f,q,u,v in start(3,1009):
 x,ch,a,c=center(f(3),u,v,q);n=len(df)-1;B=1009**n
 enc0=lambda x:sum(int(z)*1009**i for i,z in enumerate(x.to_list()))
 enc=lambda x:sum(enc0(z)*B**i for i,z in enumerate(x))
 for h,_ in faclist(ch):
  w,cols=actual(q,h,f(3),u,x,a,c,True);cs=[[enc(z) for z in c] for c in cols];ww=list(map(enc,w));cases.append('⟨'+str(df[:-1])+','+str(h.degree())+','+str(enc0(h[0]))+','+str(enc0(h[1]))+','+str(ww)+','+str(cs)+'⟩')
s+='def cases : List Rec := [\n  '+',\n  '.join(cases)+']\n'
s+='theorem allEightCentralDetectors : cases.length=8 ∧ cases.all check = true := by decide\nend RKCert.Portable.SDIRK8DepthEightCenterDefectSquare\n'
f=R.parents[1]/'lean/RKCert/ReviewedNative/SDIRK8DepthEightCenterDefectSquare.lean'
if os.environ.get('RK8_EMIT')=='1':f.write_text(s)
else:assert f.read_text()==s
