"""Regenerate the literal Lean data for the verified even projection."""
import argparse,json
from pathlib import Path
from hashlib import sha256

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('witness',type=Path)
parser.add_argument('output',type=Path)
args=parser.parse_args()
raw=args.witness.read_bytes()
assert sha256(raw).hexdigest()=='988731f83e0949fc6bba75b4ef83c8fbd55e20f78cf1690262cc6d62895be89f'
d=json.loads(raw)
def rows(f):
    x=max(x for x,y,z in f)
    y=max(y for x,y,z in f)
    v={(x,y):z for x,y,z in f}
    return [[v.get((i,j),0)for i in range(x+1)]for j in range(y+1)]
def enc(a):
    return str(a).replace(' ','')
src='''module

public import RKCert.ReviewedNative.SDIRK8EqualOpeningParityData

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic
open IntegerPolyRootReplay

'''
src+=f'def negativeProjectionData : ZP := {enc(d["strict_deflated_projection"])}\n\n'
src+=f'def negativeProjectionCarrierFactor : List ZP := {enc(rows(d["quotD"]))}\n\n'
src+=f'def negativeProjectionEvenFactor : List ZP := {enc(rows(d["quotE"]))}\n\n'
src+='end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic\n'
args.output.write_text(src)
