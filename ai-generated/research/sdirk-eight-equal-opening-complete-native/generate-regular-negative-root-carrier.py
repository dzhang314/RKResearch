"""Split the actual scaled carrier check by its five nonleading coefficients."""
import argparse
from hashlib import sha256
from pathlib import Path

p=argparse.ArgumentParser(description=__doc__)
p.add_argument('out',type=Path)
a=p.parse_args()
a.out.mkdir(parents=True,exist_ok=True)
N='RKCert.ReviewedNative.'
NS='RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening'
B='SDIRK8RegularNegativeCompactRoot'
opens='open IntegerPolyRootReplay BivariateResidue NativePencilProjection\n\n'
expr='local notation "nm" => SmallResidue.normalize 17 regularNegModulus 284\n\n'
imports=[]
rows=[]
def put(name,deps,body):
    im=''.join(f'public import {N}{k}\n' for k in deps)
    dst=a.out/(B+name+'.lean')
    dst.write_text(f'module\n\n{im}\n@[expose] public section\nnamespace {NS}\n\n{opens}{expr}{body}\n\nend {NS}\n')
    rows.append((sha256(dst.read_bytes()).hexdigest(),dst.name))
    return dst.stem

def modcol(j):
    return f'nm (IntegerPolyRootReplay.mul regularNegLeadInverse (evenColumns.getD {j} []))'
def moncol(j): return f'nm regularNegCarrierc{j:02}'
names=[]
for j in range(5):
    name=f'regular_neg_carrier_row{j}'
    names.append(name)
    imports.append(put(f'CarrierRow{j}',[B+'Data'],f'''set_option maxRecDepth 8192 in
theorem {name} : {moncol(j)} =
    {modcol(j)} := by
  decide'''))
lines=[]
for cols in (moncol,modcol):
    lines.append('[\n      '+',\n      '.join(cols(j) for j in range(6))+']')
lhs,rhs=lines
put('Carrier',[B+'Lead',*imports],f'''private theorem regular_neg_carrier_row5 : {moncol(5)} =
    {modcol(5)} := by
  have h : {modcol(5)} = [1] :=
    beq_iff_eq.mp regular_neg_leading_check
  rw [h]
  rfl

/-- Assemble the same literal carrier comparison from its six checked rows.
The monic row is the already checked leading inverse. -/
theorem regular_neg_carrier_check : regularNegFibre.carrierCheck 17 evenColumns = true := by
  apply beq_iff_eq.mpr
  change {lhs} =\n    {rhs}
  simp only [{', '.join(names[:3])},\n    {', '.join(names[3:])}, regular_neg_carrier_row5]''')
for pin,f in rows:
    print(f'{pin}  {f}')
