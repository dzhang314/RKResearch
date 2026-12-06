#!/usr/bin/env python3
"""Independent complete model replay from frozen inputs (no source downloads)."""
from run import *
from program import refs_one
from physical_compare import process
from global_interval import proc
import hashlib

def get(path,key):return next(r for r in read(BASE/path)if r['id']==key)
def main():
    a=argparse.ArgumentParser();a.add_argument('--id',default='moving-mesh-equidistribution');args=a.parse_args();key=args.id
    m=get('catalog.json',key);r=get('references.json.gz',key);S={m['id']:m for m in read(BASE/'methods.json')};T={r['id']:r for r in read(BASE/'format-tables.json.gz')};P=Program(m)
    rr=refs_one(m);assert rr==r,'reference replay changed'
    loc=local_one(P,m,T,r,S);assert loc==get('local-observations.json.gz',key),'local replay changed'
    glob=global_one(P,m,T,r,S);assert glob==get('global-observations.json.gz',key),'global replay changed'
    phys=process(m,T,loc);assert phys==get('physical-rhs-observations.json.gz',key),'physical replay changed'
    exact=proc(m,T,glob,r);assert exact==get('global-interval-checks.json.gz',key),'global interval replay changed'
    rec=dict(id=key,referenceReplay=True,localReplay=True,globalReplay=True,physicalReplay=True,globalIntervalReplay=True,
      localRecords=len(loc['observations']),globalRecords=len(glob['observations']),physicalRecords=len(phys['observations']),physicalFailures=len(phys['failures']))
    dump(BASE/'independent-replay.json',rec);print('PASS',rec)
if __name__=='__main__':main()
