"""Generate actual signed integer arithmetic for each power of z in the nine-chain contraction."""
from pathlib import Path
import sys
from measure import prep,D8
d=Path(__file__).resolve().parent;path=d.parents[1]/'lean/RKCert/ReviewedNative'
nat=lambda n:'0x'+format(abs(int(n)),'x');integer=lambda n:('-' if int(n)<0 else '')+nat(n)
def zpoly(v):return '['+', '.join(integer(i)for i in v)+']'
def emit(r,atoms,fi):
 c,terms,quot,n=fi;ns='SDIRK9ActualChainNinePack'+str(r);s='module\n\npublic import RKCert.ReviewedNative.IntegerPolyPacking\n\n@[expose] public section\n\n/-! Cleared actual degree-nine chain contraction, coefficient '+str(r)+' of the cubic generator. -/\nnamespace RKResearch.Certified.'+ns+'\nopen IntegerPolyRootReplay IntegerPolyRootReplay.Packing\n\n'
 for nm in sorted(set(k for v,a,b in terms for k in(a,b))):s+=f'def {nm} : ZP := {zpoly(atoms[nm])}\n'
 s+=f'def diagonal : ZP := {zpoly(D8)}\ndef quotient : ZP := {zpoly(quot)}\n'
 expr=[f'(.coeff ({integer(t)}) (.times (.atom {a}) (.atom {b})))'for t,a,b in terms]
 if c:expr.append(f'(.atom [{integer(c)}])')
 while len(expr)>1:expr=['(.plus '+expr[i]+' '+expr[i+1]+')'if i+1<len(expr)else expr[i]for i in range(0,len(expr),2)]
 s+=f'def expression : Expr := {expr[0]}\ndef radix : Nat := 2^{n}\n\nset_option maxRecDepth 20000\nset_option maxHeartbeats 0\n\n'
 s+='theorem packed : Packing.read (radix : Int) expression = eval diagonal (radix : Int) * eval quotient (radix : Int) := by decide +kernel\n'
 s+='theorem bound_checked : Packing.bound expression + norm diagonal * norm quotient < radix := by decide +kernel\n'
 s+='theorem chainCoefficient {R : Type*} [CommRing R] (x : R) (h : eval diagonal x = 0) :\n    Packing.read x expression = 0 := quotient_from_packed x h packed bound_checked\n\nend RKResearch.Certified.'+ns+'\n'
 p=path/(ns+'.lean')
 if '--emit'in sys.argv:p.write_text(s)
 else:assert p.read_text()==s
 return len(s)
if __name__=='__main__':
 a,g=prep();print('complete source bytes for three original z coefficient gates',[emit(r,a,f)for r,f in enumerate(g)])
