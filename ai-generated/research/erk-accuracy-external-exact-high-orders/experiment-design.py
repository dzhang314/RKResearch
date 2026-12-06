"""Freeze one-step comparator extension before observing any new error outcomes."""
import json
from core import sha,dump,gzread
from pathlib import Path
import argparse
ap=argparse.ArgumentParser();ap.add_argument('--prior',type=Path,required=True);q=ap.parse_args()
T=json.load(open('external-tables.json'))
S=gzread('scores.json.gz')
old=gzread(q.prior/'scores.json.gz')
P=[k for k,z in old.items() if z['group']=='published' and z['order'] in (6,7,8)]
D={'newOutputs':sorted(T),'newCount':len(T),'newPedigrees':sorted({z['family']for z in T.values()}),
 'priorComparatorOutputs':P,
 'priorHashes':{n:sha(q.prior/n) for n in ('models.json','references.json.gz','scores.json.gz','observations.json.gz','predictions.json.gz','sample.py','models.py','jets.py','prepare.py')},
 'exactTableauHashes':{n:sha(n)for n in ('external-tables.json','audit.json','residuals.json.gz','independent-replay.json','scores.json.gz')},
 'models':len(json.load(open(q.prior/'models.json'))),'statesPerModel':6,'stepsPerState':3,
 'q':[11,24,53],
 'outcomes':['intended exact local truncation','represented-coefficient increment leakage','input rounding','direct Butcher RNE arithmetic','oracle RHS direct Butcher RNE arithmetic','total increment','stored output'],
 'predictions':['relative/conventional L1,L2,Linf','linear order and first chain residual','signed principal and signed two-grade local error','binary first leakage grade then magnitude','signed leakage through grade 3','K0','sumB','maxA','unit absolute path majorant','context small-step energy'],
 'comparisonScope':'No fitting; same order, each of the five prior frozen model mechanisms, same state/step/format, equal independent author pedigree pair then equal constituent formula pair. Primary new-vs-old cross-pedigree and all pairs containing a new method; p9 new-only distinct-family. p10 single source descriptive only. Format failures/invalid stages reported and excluded conditionally with coverage, not imputed. No new ODE census entries.',
 'rmsArithmetic':'Six-state RMS within each model/step/format; an incomplete six-state set is not compared. Stored state arithmetic separate from increment.',
 'references':'Prior independently certified endpoints. The exact algebraic intended coefficient output is independently enclosed by Arb; difference from 320-bit direct Butcher computation and 448-bit interval audit on each state/step. Formal Taylor predictions use exact real algebraic coefficients enclosed via Arb power series; check lower coefficients and signed next grades, compare to exact rational Taylor of frozen RHS.'}
dump('design.json',D)
print(len(T),len(P),len(D['newPedigrees']),D['models'],flush=True)
