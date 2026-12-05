"""Generate local principal Gram matrices at grades 7 and 8 from existing atlas states."""
from pathlib import Path
import sys,json,numpy as np
H=Path(__file__).resolve().parent
COV=next(d for d in (H.parent/'coverage',H.parent/'erk-accuracy-measures-geometry-coverage')if (d/'atlas_coverage.py').is_file());sys.path.insert(0,str(COV))
from atlas_coverage import initial_forms
def main(atlas):
    sys.path.insert(0,str(atlas));import jet
    a=json.loads((atlas/'catalog.json').read_text());s=json.loads((atlas/'states.json').read_text())
    f,v,err=initial_forms(a,jet,[6,7],s)
    np.savez_compressed(H/'atlas-mid-grams.npz',**{f'p{p}/{r["id"]}':r['Q']for p,x in f.items()for r in x})
    print('max Taylor cross-check discrepancy',err)
if __name__=='__main__':main(Path(sys.argv[1]).resolve())
