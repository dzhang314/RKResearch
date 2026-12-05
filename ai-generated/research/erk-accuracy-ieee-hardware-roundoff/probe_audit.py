#!/usr/bin/env python3
"""Exact integer predictions of native corner cases; independent RN conversion audit."""
from common import *
import random,collections
def main():
    observed=json.loads((BASE/'probes.json').read_text())
    checks={};rng=random.Random(0xAABB1122)
    for fmt,(p,emin,emax,k)in FORMATS.items():
        m=pow2(emin-p+1);u=pow2(-p);one=Q(1);x=1+2*u
        mx=(2-pow2(1-p))*pow2(emax)
        z=bits_exact(0,fmt);r=lambda a:bits_exact(a,fmt)
        expect={'cancelling-weights-worse':[r(x),r(x+2*u)],
                'reordered-weights-better':[r(x+2*u),r(x)],
                'subnormal-tie':[r(m),r(2*m)],'half-min-normal':[r(pow2(emin-1))]*2,
                'overflow-cancellation':[r(2*mx),r(mx)],'tiny-euler':[r(2*m)]*2,
                'stagnation':[r(1)]*2,'compensated-stagnation':[r(1+1024*u/2),z]}
        eq=observed[f'{fmt}/0'];assert eq==expect,(fmt,eq,expect)
        ftz=dict(expect,**{'subnormal-tie':[z,z],'half-min-normal':[z,z],'tiny-euler':[z,z]})
        assert observed[f'{fmt}/1']==ftz
        # Independent exact tie-even integer kernel vs MPFR IEEE rounding.
        probes=[0,m/2,-m/2,3*m/2,-3*m/2,5*m/2,5*m/2-m/1024,m,
         pow2(emin)-m/2,pow2(emin)-3*m/2,pow2(emin)+m/2,
         mx,mx+pow2(emax-p),mx+pow2(emax-p+1),mx-pow2(emax-p),-mx,-mx-pow2(emax-p)]
        for i in range(2048):
            a=rng.getrandbits(2*p+3);d=rng.getrandbits(2*p+1)|1;e=rng.randrange(emin-p-5,emax+6)
            probes.append(Q(a,d)*pow2(e)*(-1 if i%2 else 1))
        # Check every published coefficient, independently rounded initial state,
        # clock and nominal h used in the frozen experiment.
        for T in METHODS.values():probes.extend([Q(x)for r0 in T['A']for x in r0]+list(map(Q,T['b']))+list(map(Q,T['c'])))
        for m0 in MODELS:
            probes.extend(map(Q,m0['stepDesign']))
            for st in m0['states']:probes.extend([Q(st['t']),*map(Q,st['y'])])
        subnorm=ov=zero=0
        with G.context(G.ieee(fmt)):
            for a in probes:
                y=G.mpfr(a);bb=bits_native(y,fmt);want=r(a)
                assert samebits(bb,want,fmt),(fmt,str(a),bb,want)
                # MPFR should retain sign on nonzero underflow, too.
                if a:assert bb==want
                if G.is_infinite(y):ov+=1
                elif not y:zero+=1
                elif abs(y)<G.exp2(emin):subnorm+=1
        coeff={}
        for name,v in METHODS.items():
            A,b,c=table(v,fmt);u=pow2(-p)
            clock=[cc-sum(a for j,a in r0)for cc,r0 in zip(c,A)]
            coeff[name]={'consistencyLeakageOverU':str((sum(a for j,a in b)-1)/u),
                         'clockSumMismatchOverU':list(map(str,[v0/u for v0 in clock])),
                         'numberNonzeroClockMismatches':sum(1 for x in clock if x)}
        checks[str(fmt)]={'exactPrediction':expect,'FTZNonIEEEExpected':ftz,'conversionsReplayed':len(probes),
           'overflowCases':ov,'subnormalCases':subnorm,'zeroCases':zero,'roundedTableauDiagnostics':coeff}
    dump(BASE/'probe-audit.json',checks)
    print({f:{k:v[k]for k in ['conversionsReplayed','overflowCases','subnormalCases','zeroCases']}for f,v in checks.items()})
if __name__=='__main__':main()
