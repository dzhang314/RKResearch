#!/usr/bin/env python3
"""Leading sequential-summation sensitivity vs measured arithmetic increment.
Usage: python arithmetic.py /path/to/RKResearch/ai-generated/research"""
from pathlib import Path
import gzip, json, statistics, sys
from fractions import Fraction as F
from collections import defaultdict
from itertools import accumulate
from scipy.stats import spearmanr
import profile as pf
def main(root):
    test=pf.load(root);scores={}
    for m,(p,(A,b)) in test.suite.items():
        b=list(map(F,filter(bool,b)));s=list(accumulate(b))[1:]
        def pow2(x):return x!=0 and abs(x.numerator)&(abs(x.numerator)-1)==0 and x.denominator&(x.denominator-1)==0
        z=[v for v in b if not pow2(v)]
        scores[m]=(sum(map(abs,b)),sum(map(abs,b+s)),sum(v*v for v in b+s),sum(map(abs,z+s)),sum(v*v for v in z+s))
    groups=json.loads(gzip.decompress((root/'erk-accuracy-measures-domain-holdout/aggregates.json.gz').read_bytes()))
    idx=groups['metrics'].index('scaledArithmeticIncrement')
    E={(m,n,d,q):v[idx][1] for m,n,dom,d,q,k,v in groups['groups']}
    domains={n:dom for m,n,dom,*rest in groups['groups']}
    for col,name in enumerate(('weight1','sequential1','sequential2','binarySequential1','binarySequential2')):
        out=[]
        for p in range(2,6):
            dd=defaultdict(list);ms=[m for m in scores if test.suite[m][0]==p]
            for n in domains:
                for d in (1,2):
                    for q in (24,53):
                        x=[float(scores[m][col]) for m in ms];y=[E[m,n,d,q] for m in ms]
                        if len(set(x))>1 and len(set(y))>1:dd[domains[n]].append(float(spearmanr(x,y).statistic))
            out.append(round(statistics.median(statistics.median(v) for v in dd.values()),3))
        print(name,*out)
if __name__=='__main__':main(Path(sys.argv[1]).resolve())
