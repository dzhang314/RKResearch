"""Optional crosscheck against the independently certified algebraic optimum enclosures, without copying them."""
from order4_application import *
import argparse,hashlib
def main():
    pa=argparse.ArgumentParser();pa.add_argument('certified_tables',type=Path);pa.add_argument('--out',type=Path,default=B/'optimal-rounding-audit.json');a=pa.parse_args()
    J=json.loads(a.certified_tables.read_text())['methods'];p=json.loads((B/'order4-precision.json').read_text())['near_optimal_clock_sources'];out={}
    def fl(tab,q):
        with G.context(precision=q):return [Q(G.mpfr(v)) for row in [*tab[0],tab[1]] for v in row]
    for name,(x,y) in p.items():
        k=('relative-'+name[4:]) if name.startswith('rel-') else 'conventional-'+name
        A,b=J[k]['tableau'];target=table(A,b);own=generic(Q(x),Q(y));checks={}
        for q in (11,24,53):
            assert fl(target,q)==fl(own,q);checks[str(q)]=True
        out[k]=checks
    d=dict(certified_source_sha256=hashlib.sha256(a.certified_tables.read_bytes()).hexdigest(),all_coefficients_identical_to_certified_rounding=out)
    a.out.write_text(json.dumps(d,indent=1,sort_keys=True)+'\n');print(d)
if __name__=='__main__':main()
