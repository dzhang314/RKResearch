"""Generate per-method actual principal local coefficient on independent atlas states."""
import sys,json,math
from pathlib import Path
import numpy as np
from atlas_coverage import initial_forms
from hierarchy import trees,weights,fac
H=Path(__file__).resolve().parent
def main(base,atlas=None):
    atlas=base/'structure_atlas' if atlas is None else atlas
    sys.path.insert(0,str(base));sys.path.insert(0,str(atlas));import jet,tables
    case=json.loads((atlas/'catalog.json').read_text());state=json.loads((atlas/'states.json').read_text())
    forms,valid,err=initial_forms(case,jet,[5,6,7,8],state);inv=tables.load();out={}
    for p in range(5,9):
        r={}
        for n,m in inv.items():
            if m['p']!=p:continue
            w=weights(m['tab']);r[n]=np.array([float(fac(t)*w(t)-1) for t in trees(p+1)])
        out[str(p)]={}
        for x in forms[p]:
            L=x['L'];d=L.shape[0];metrics={}
            for n,rr in r.items():
                z=float(np.linalg.norm(L@rr)/math.sqrt(d));base=float(np.linalg.norm(L,axis=0)@np.abs(rr)/math.sqrt(d))
                metrics[n]=[z, (z/base if base else None)]
            out[str(p)][x['id']]={'principalMagnitudeAndCancellationRatio':metrics,'trace':x['trace'],'dimension':d}
    (H/'principal-atlas.json').write_text(json.dumps(out,sort_keys=True,separators=(',',':'))+'\n')
    print('Generated all p5–8 principal predictions, max cross-replay',err)
if __name__=='__main__':main(Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve() if len(sys.argv)>2 else None)
