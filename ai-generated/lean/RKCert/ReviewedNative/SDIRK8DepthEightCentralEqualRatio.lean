module

public import Init

@[expose] public section
namespace RKCert.Portable.SDIRK8DepthEightCentralEqualRatio

def ratio0 : Bool := (0x43f68590d159b6122ba4c04d18abc6a1a69a35fd*0x19a5bf0238bc5b990cd5e2b78+0x1d3f0d7b49f2c7b454284f5400d6e65eb*0x2c7b0f90579c8e72fe5bceee7be931942+1008 : Nat) == 1009*0x165b306e35ff2e8aaf46ed541fef73ad39721e0edcae903fc3de9d9a5d442fe
def ratio1 : Bool := (0x570e4035819c33735d5f0552c7b3aeb4a89cc80a*0x1fe86898c15477d4cdcdf0057+0x28b818881f2c1d7b857ae6cdacf8b01f6*0x49ba1d14a3681a07d8a6f6177dd8aa96+1060 : Nat) == 1061*0x57293182c03a13aa5cb1b01045c6fea3274989263b5c8ace93d3566eb58496
def ratio2 : Bool := (0x5ca92e31b08b1355f12f34985d0b5589ec9606c5*0x724d83a17a6b7f002fac09a3c+0x2bf6a732b2475f0d87799f6fff1e40286*0x178e9171d15f50a55a5bfd0a1a83ac30a+1008 : Nat) == 1009*0x1aeb5f2da0826562a38e390571189bff045bf2f95a6c9e0d7ed8ad62d1c34d8
def ratio3 : Bool := (0x763c0bfdd2de1630c9d3a83b7e0aeed659cff175*0x9064a2372aa7f8493757c4680+0x2470b921a6b53785afe2c67ef399315a4*0x15b91f6af58b6d3986661f3bddde3fb3b+1018 : Nat) == 1019*0x1d2eef6cb4052fbca8729166371f23a05dd1c14eddc21b5df3071fd2d14a6f2
def ratio4 : Bool := (0x3adac304c525479e98a9f2d583e03376710cf2b*0x7c32c13d859b6330750d3a59b+0x1f147f82cdcc0f70dea786739aaa2ac33*0x2a2135302d5e84964108fae863efb795+1018 : Nat) == 1019*0x1bbba70c22be7a74fbad2f766560ca572bda1a28cf9ffdd4fd675ef4929976
def ratio5 : Bool := (0x8eeeb49c5d7934d453903ff8e3127d437878d170*0x62259c725ed12b89c45ba4626+0x28a0058edc750ac8db22734eccdf48697*0x1a6cd4351401c4d198400dac35c68974d+1020 : Nat) == 1021*0x1e901b52fe6ede7e990fb59f99330ffa2df1da7da32fd215d3fd782599cac53
def ratio6 : Bool := (0x58ceaa91ef46d1ff2640ec4a77c91b91357f1892*0xc348ba6ffffd8aea11227bf8e+0x1903b79236064c1626ad501b660fa2981*0xd1e57210a8079e2d79e02404a90b40dd+1008 : Nat) == 1009*0x16643eaf51aea0ae9b276e8d05bc5ce8ea04a6a74240cc7da749c6fb10550d9
def ratio7 : Bool := (0x6cf371d4a9baf74b408e9467e136f014a73741c8*0x30df1b561f09195d6802b756c+0x97373128ab7333f881a869e980a01967*0x1d6329f223e4aa13f303c701c711ec40d+1018 : Nat) == 1019*0x99616cb341f1f4056834cd8cf2dde4fc39101f16a5f789778c81c6bd05aeaf

def add (p x y : Nat) : Nat := (x%p+y%p)%p + p*((x/p+y/p)%p)
def mul (p A B x y : Nat) : Nat :=
  let a := x%p; let b := x/p; let c := y%p; let d := y/p
  let v := (a*c+p-(A*b*d)%p)%p
  let w := (a*d+b*c+p-(B*b*d)%p)%p
  v+p*w
def cut (p A B : Nat) (s : List Nat) (cols : List (List Nat)) : Bool :=
  let vals := cols.map (fun c => (s.zipWith (mul p A B) c).foldl (add p) 0)
  s.length==5 && cols.length==5 && cols.all (fun c => c.length==5) &&
    (vals.take 4).all (fun x => x==0) && vals[4]! != 0
def square0 : Bool := cut 1009 40 1008 [609616, 21398, 1015948, 224336, 1] [[565, 263, 519, 912, 199153], [113, 796, 462, 204, 284821], [628, 133, 130, 510, 488753], [0, 0, 926, 246, 639841], [852, 896, 494, 82, 470345]]
def square1 : Bool := cut 1019 919 1018 [729762, 599076, 999690, 432827, 1] [[35, 730, 947, 835, 792954], [935, 104, 379, 252, 405750], [813, 726, 109, 116, 340462], [0, 0, 548, 795, 665465], [561, 755, 277, 312, 166310]]

theorem everyEqualEndArithmetic : (ratio0 && ratio1 && ratio2 && ratio3 && ratio4 && ratio5 && ratio6 && ratio7 && square0 && square1) = true := by decide

end RKCert.Portable.SDIRK8DepthEightCentralEqualRatio

#print axioms RKCert.Portable.SDIRK8DepthEightCentralEqualRatio.everyEqualEndArithmetic
