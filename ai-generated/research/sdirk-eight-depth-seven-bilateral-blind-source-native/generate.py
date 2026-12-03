"""Original integer norms and explicit Bezout witnesses; no prime selection."""
from flint import fmpq_poly as Q
from pathlib import Path
import argparse,json,re,ast
ap=argparse.ArgumentParser();ap.add_argument('--repo',required=True,type=Path);ap.add_argument('--emit',type=Path)
a=ap.parse_args();ai=a.repo.resolve()/'ai-generated'
co=json.loads((ai/'research/sdirk-eight-ten-stage-depth-seven-finite-real-diagonals/candidates.json').read_text())['factors']
def val(k,d):
    j=(ai/('lean/RKCert/ReviewedNative/SDIRK8DelayedPhaseData%d.lean'%d)).read_text()
    fld=lambda s:re.search(r'^def '+k+s+r' : \w+:=(.*)$',j,re.M).group(1)
    return Q(ast.literal_eval(fld('N'))),int(fld('D'))
def ints(p):assert p.denom()==1;return '['+','.join(str(int(v)) for v in p)+']'
g=Q([0,1])
for d in [7,28]:
    p=Q(co['d'+str(d)])
    if d==7:
        K,k=val('shift7',7);U,n=val('product7',7);assert 2*k==n
        A=-n-2*K;B=2*K-U
    else:X,n=val('clock28',28);A=-X;B=Q(0)
    At=lambda x,b:n*x*x+A*x*b+B*b*b
    C=A*B+9*g*n*B-6*g**3*n*n;D=A*A-n*B+9*g*n*A+18*g*g*n*n
    gs={'gauss':Q([1,-20,90,-140,70]),'half':1-2*g,'donor':1-6*g+7*g*g,
        'source':At(g,1),'sink':At(1-g,1),'next':At(2-g,3),'cubic':n*C*C-A*C*D+B*D*D}
    out='''module

public import RKCert.ReviewedNative.SDIRK8PhaseGuardCircuit

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.Phases
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing Bilateral RKCert.Portable.SDIRK8DepthSevenRealDiagonals

'''
    for key,v in gs.items():
        h,s,_=(v%p).xgcd(p);assert h==1
        n0=int(s.denom());S=s*n0;quot,rem=divmod(v*S-n0,p)
        assert n0 and not rem and quot.denom()==1 and quot.degree()<160
        # Each original circuit has only additions and multiplications, with
        # atomic degree at most 27; a separate signed bound is checked by Lean.
        nm=key+str(d)
        out+=f'def {nm}I : ZP:={ints(S)}\ndef {nm}D : ℤ:={n0}\n'
        out+='set_option maxRecDepth 8192 in\nset_option maxHeartbeats 8000000 in\n'
        out+=f'theorem {nm}C : decodedCheck {2**3072} 160 (unitExpr (guardE m{d} .{key}) {nm}I {nm}D) d{d}=true := by decide\n\n'
        print('d%d'%d,key,'exact degree',v.degree(),'inverse scalar bits',n0.bit_length(),'integral quotient degree',quot.degree())
    out+=f'theorem strong{d} '+'{K : Type*} [Field K] [CharZero K] {g : K} '+f'(h : eval d{d} g=0) : Strong m{d} g := by\n'
    out+='  intro k\n  cases k with\n'
    for key in gs:
        nm=key+str(d);out+=f'  | {key} => exact certified_nonzero _ _ _ _ g (by decide) h {nm}C\n'
    out+='\nend RKResearch.Certified.Graded.IntegralWord.Delayed.Phases\n'
    if a.emit:(a.emit/('SDIRK8BilateralGuard%d.lean'%d)).write_text(out)
