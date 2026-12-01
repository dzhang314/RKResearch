"""Check specific root products, moment pairings, actual individual weights, five source-linears and both source squares."""
from pathlib import Path
import json,os
from certify import R,k,sy,op,factorial,Fq,PC
j=json.loads((R/'control.json').read_text());prime=1009;parts=[];physical=None
for tag in ('D42','D48'):
 case=min(j[tag],key=lambda t:(len(t['v']),t['v']));d=case['v'];f=Fq(prime,1) if len(d)==2 else Fq(modulus=PC(prime)(d),var='v');v=f(-d[0]) if len(d)==2 else f.gen();P,C,W,G=k.setup(f,v,tag);x=-G[0]/G[1];g=f(3);A=C[0][0](x)/C[0][1](x);B=C[1][0](x)/C[1][1](x);sigma=[g*(1+x),g*(1+3*x/2),1-B,1-A,1-g*(1+2*v),1-g*(1+v),1-g];uv=[f(441)*g,f(572)*g];enc=lambda a:sum(int(k)*prime**t for t,k in enumerate(a.to_list()));targets=[enc(f(1)/(i+1)) for i in range(8)];parts.append('⟨'+str(d[:-1])+','+str(list(map(enc,sigma)))+','+str(targets)+','+str(enc(f(case['residuals'][0])))+'⟩')
 if tag=='D42':physical=[[v[0] if v else 0 for v in col] for col in case['physical']];sq=[a[0] for a in case['residuals'][1:]]
 else:
  er=op.head(g,v);ms=[k.mix([f(0)]*i+[f(factorial(i))],'',er,g)/40320 for i in range(6)];parts.append('⟨'+str(d[:-1])+','+str(list(map(enc,uv+sigma[:2]+[sigma[3]])))+','+str(list(map(enc,ms)))+','+str(enc(f(case['residuals'][1])))+'⟩')
old=R.parent/'sdirk-eight-depth-eight-long-ordinary-finite-diagonals';src=(R.parents[1]/'lean/RKCert/ReviewedNative/SDIRK8DepthEightLongFrontFinite.lean').read_text();s=src[:src.index('structure Receipt')].replace('SDIRK8DepthEightLongFrontFinite','SDIRK8DepthEightAllFinite')
s+='''def neg (n a : Nat) := pack n (fun j => (prime-dig a j)%prime)
def lin (f : List Nat) (a : List Nat) (t : Nat) : List Nat :=
  (0::a).zipWith (fun x y => add f.length x (mul f (neg f.length t) y)) (a++[0])
structure Nod where
  f : List Nat
  roots : List Nat
  moms : List Nat
  expect : Nat
def nodok (r : Nod) : Bool :=
  let poly := r.roots.foldl (lin r.f) [1]
  let s := (poly.zipWith (mul r.f) r.moms).foldl (add r.f.length) 0
  r.roots.length+1==r.moms.length && s==r.expect && s != 0
''';s+='def nodal : List Nod := [\n'+',\n'.join(parts)+']\n';cs,bs,ts=physical;s+='def clocks : List Nat := '+str(cs)+'\ndef weights : List Nat := '+str(bs)+'\ndef taps : List Nat := '+str(ts)+'\ndef invWeights : List Nat := '+str([pow(x,-1,prime) for x in bs])+'\n';s+='''def moments (q : List Nat) (j : Nat) := (clocks.zipWith (fun c b => b*c^j) q).sum % prime
def sqRows := taps.zipWith (fun t i => (t*t*i)%prime) invWeights
def physical : Bool :=
  clocks.length==9 && weights.length==9 && taps.length==9 && invWeights.length==9 &&
  (weights.zipWith (fun b i => (b*i)%prime==1) invWeights).all id &&
  (List.range 8).all (fun j => ((j+1)*moments weights j)%prime==1) &&
  (List.range 5).all (fun j => moments taps j==0) &&
'''+f'  moments sqRows 0=={sq[0]} && moments sqRows 1=={sq[1]} && moments sqRows 0 != 0 && moments sqRows 1 != 0\n';s+='''theorem nodalControls : nodal.all nodok = true := by decide
theorem individualSourceSquares : physical = true := by decide
end RKCert.Portable.SDIRK8DepthEightAllFinite
#print axioms RKCert.Portable.SDIRK8DepthEightAllFinite.nodalControls
#print axioms RKCert.Portable.SDIRK8DepthEightAllFinite.individualSourceSquares
''';path=R.parents[1]/'lean/RKCert/ReviewedNative/SDIRK8DepthEightAllFinite.lean'
if os.environ.get('RK8_EMIT')=='1':path.write_text(s)
else:assert path.read_text()==s
print('three true nodal products and nine individual weights/taps, all linear and both nonlinear controls transported')
