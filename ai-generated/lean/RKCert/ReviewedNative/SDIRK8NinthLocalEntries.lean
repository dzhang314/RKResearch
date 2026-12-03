module

public import RKCert.ReviewedNative.SDIRK8NinthLocalRule
public import RKCert.ReviewedNative.SDIRK8CutTensorData
public import RKCert.ReviewedNative.SDIRK8FiveMarkNinth

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.LocalRead
open SmallProjectiveCubicCut IntegerPolyRootReplay PackedCuts ShiftedWords GradedPathHeight

structure Entry where
  t : Tri ZP
  i : ℕ
  j : ℕ
  k : ℕ
  early : List ℕ
  late : List ℕ

def padded (u : Bi ZP) : Tri ZP := ⟨u,⟨[],[],[],[]⟩⟩
def actual {K : Type*} [Zero K] (v : ℕ→K) (n : ℕ) : K := if n=0 then 0 else v n
def genuine {K : Type*} [Field K] (g : K) (v : ℕ→K) (e : Entry) :=
  (onTri (fun p:ZP=>eval p g) e.t).eval
    ⟨actual v e.i,1⟩ ⟨actual v e.j,1⟩ ⟨actual v e.k,1⟩=0

def scheduled {K : Type*} [Field K] (g : K) (clock : ℕ→K) (e : Entry) :=
  covariance 7 g (e.early.map (fun r=>(r,clock r))) (e.late.map (fun r=>(r,clock r)))=0

def e1p3 : Entry := ⟨padded s1234.ac,1,3,0,[1],[3]⟩

def e1p34 : Entry := ⟨s1234.acd,1,3,4,[1],[3,4]⟩

def e1p35 : Entry := ⟨s1235.acd,1,3,5,[1],[3,5]⟩

def e1p36 : Entry := ⟨s1236.acd,1,3,6,[1],[3,6]⟩

def e1p4 : Entry := ⟨padded s1234.ad,1,4,0,[1],[4]⟩

def e1p45 : Entry := ⟨s1245.acd,1,4,5,[1],[4,5]⟩

def e1p46 : Entry := ⟨s1246.acd,1,4,6,[1],[4,6]⟩

def e1p5 : Entry := ⟨padded s1235.ad,1,5,0,[1],[5]⟩

def e1p56 : Entry := ⟨s1256.acd,1,5,6,[1],[5,6]⟩

def e1p6 : Entry := ⟨padded s1236.ad,1,6,0,[1],[6]⟩

def e12p4 : Entry := ⟨s1234.abd,1,2,4,[1,2],[4]⟩

def e12p5 : Entry := ⟨s1235.abd,1,2,5,[1,2],[5]⟩

def e12p6 : Entry := ⟨s1236.abd,1,2,6,[1,2],[6]⟩

def e13p5 : Entry := ⟨s1345.abd,1,3,5,[1,3],[5]⟩

def e13p6 : Entry := ⟨s1346.abd,1,3,6,[1,3],[6]⟩

def e14p6 : Entry := ⟨s1456.abd,1,4,6,[1,4],[6]⟩

def e2p4 : Entry := ⟨padded s1234.bd,2,4,0,[2],[4]⟩

def e2p45 : Entry := ⟨s2345.acd,2,4,5,[2],[4,5]⟩

def e2p46 : Entry := ⟨s2346.acd,2,4,6,[2],[4,6]⟩

def e2p5 : Entry := ⟨padded s1235.bd,2,5,0,[2],[5]⟩

def e2p56 : Entry := ⟨s2356.acd,2,5,6,[2],[5,6]⟩

def e2p6 : Entry := ⟨padded s1236.bd,2,6,0,[2],[6]⟩

def e23p5 : Entry := ⟨s2345.abd,2,3,5,[2,3],[5]⟩

def e23p6 : Entry := ⟨s2346.abd,2,3,6,[2,3],[6]⟩

def e24p6 : Entry := ⟨s2456.abd,2,4,6,[2,4],[6]⟩

def e3p5 : Entry := ⟨padded s1345.bd,3,5,0,[3],[5]⟩

def e3p56 : Entry := ⟨s3456.acd,3,5,6,[3],[5,6]⟩

def e3p6 : Entry := ⟨padded s1346.bd,3,6,0,[3],[6]⟩

def e4p6 : Entry := ⟨padded s1456.bd,4,6,0,[4],[6]⟩

def entries : List Entry := [e1p3,e1p34,e1p35,e1p36,e1p4,e1p45,e1p46,e1p5,e1p56,e1p6,e12p4,e12p5,e12p6,e13p5,e13p6,e14p6,e2p4,e2p45,e2p46,e2p5,e2p56,e2p6,e23p5,e23p6,e24p6,e3p5,e3p56,e3p6,e4p6]

def v0 : ClockValue := ⟨[77,-3786,80360,-940800,6728400,-30213120,83966400,-135475200,98784000],12⟩
def v1 : ClockValue := ⟨[-74,3795,-80360,940800,-6728400,30213120,-83966400,135475200,-98784000],3⟩
def v10 : ClockValue := ⟨[-65,3786,-80360,940800,-6728400,30213120,-83966400,135475200,-98784000],12⟩
def v11 : ClockValue := ⟨[0,3],1⟩
def v12 : ClockValue := ⟨[1,5],3⟩
def v13 : ClockValue := ⟨[2,1],3⟩
def v14 : ClockValue := ⟨[40,-1903,40180,-470400,3364200,-15106560,41983200,-67737600,49392000],3⟩
def v15 : ClockValue := ⟨[1],2⟩
def v16 : ClockValue := ⟨[379,-18954,401800,-4704000,33642000,-151065600,419832000,-677376000,493920000],24⟩
def v17 : ClockValue := ⟨[83,-3798,80360,-940800,6728400,-30213120,83966400,-135475200,98784000],12⟩
def v18 : ClockValue := ⟨[95,-3810,80360,-940800,6728400,-30213120,83966400,-135475200,98784000],24⟩
def v19 : ClockValue := ⟨[77,-3794,80360,-940800,6728400,-30213120,83966400,-135475200,98784000],4⟩
def v2 : ClockValue := ⟨[77,-3792,80360,-940800,6728400,-30213120,83966400,-135475200,98784000],6⟩
def v20 : ClockValue := ⟨[-367,18966,-401800,4704000,-33642000,151065600,-419832000,677376000,-493920000],12⟩
def v21 : ClockValue := ⟨[-355,18954,-401800,4704000,-33642000,151065600,-419832000,677376000,-493920000],24⟩
def v22 : ClockValue := ⟨[157,-7608,160720,-1881600,13456800,-60426240,167932800,-270950400,197568000],6⟩
def v23 : ClockValue := ⟨[379,-18966,401800,-4704000,33642000,-151065600,419832000,-677376000,493920000],12⟩
def v24 : ClockValue := ⟨[163,-7614,160720,-1881600,13456800,-60426240,167932800,-270950400,197568000],12⟩
def v25 : ClockValue := ⟨[80,-3811,80360,-940800,6728400,-30213120,83966400,-135475200,98784000],3⟩
def v26 : ClockValue := ⟨[83,-3816,80360,-940800,6728400,-30213120,83966400,-135475200,98784000],6⟩
def v27 : ClockValue := ⟨[77,-3796,80360,-940800,6728400,-30213120,83966400,-135475200,98784000],6⟩
def v28 : ClockValue := ⟨[77,-3799,80360,-940800,6728400,-30213120,83966400,-135475200,98784000],3⟩
def v29 : ClockValue := ⟨[391,-19014,401800,-4704000,33642000,-151065600,419832000,-677376000,493920000],12⟩
def v3 : ClockValue := ⟨[-73,3794,-80360,940800,-6728400,30213120,-83966400,135475200,-98784000],4⟩
def v30 : ClockValue := ⟨[77,-3800,80360,-940800,6728400,-30213120,83966400,-135475200,98784000],2⟩
def v4 : ClockValue := ⟨[-75,3800,-80360,940800,-6728400,30213120,-83966400,135475200,-98784000],2⟩
def v5 : ClockValue := ⟨[-74,3799,-80360,940800,-6728400,30213120,-83966400,135475200,-98784000],3⟩
def v6 : ClockValue := ⟨[-77,3834,-80360,940800,-6728400,30213120,-83966400,135475200,-98784000],12⟩
def v7 : ClockValue := ⟨[-71,3792,-80360,940800,-6728400,30213120,-83966400,135475200,-98784000],6⟩
def v8 : ClockValue := ⟨[74,-3783,80360,-940800,6728400,-30213120,83966400,-135475200,98784000],3⟩
def v9 : ClockValue := ⟨[-71,3796,-80360,940800,-6728400,30213120,-83966400,135475200,-98784000],6⟩
def vZero : ClockValue := ⟨[],1⟩

end RKResearch.Certified.Graded.IntegralWord.LocalRead
