"""Compare the new rational functions with all coefficients of the earlier independent solver."""
from pathlib import Path
from hashlib import sha256
from importlib.util import spec_from_file_location,module_from_spec
import sys,os,re,json,ast
from flint import nmod_poly as P
d=Path(__file__).resolve().parent;r=Path(sys.argv[1]).resolve()if len(sys.argv)>1 else d.parent
l=d.parents[1]/'lean/RKCert/ReviewedNative'
os.environ['RK_RESEARCH_DIR']=str(r)
f=r/'scalar-fibre-complete-reduction/independent.py'
assert sha256(f.read_bytes()).hexdigest()=='49c3231088c64a01313c336fb9a3dceb7d704fc2e262130e95e488ab9f72a4c0'
spec=spec_from_file_location('independent',f);j=module_from_spec(spec);spec.loader.exec_module(j)
archive=json.loads((r/'sdirk-eight-depth-nine-no-vertical-ends/controls.json').read_text())
for p in (1009,1013,1033):
    def pol(s):return P([x%p for x in s],p)
    for u,n in [(1,'One'),(2,'Two')]:
        t=(l/f'SDIRK8SingleRatio{n}Relation.lean').read_text()
        def which(name):return pol(ast.literal_eval(re.search('^def '+name+' : ZP := (.*)$',t,re.M)[1]))
        a,b=(which(n)for n in ['ratioIntercept','ratioSlope'])
        D=pol(next(q['field']for q in archive if q['kind']=='single'and q['u']==u))
        v=pol(j.phase(u,p)['values']['v'])
        assert b.gcd(D)==1 and (a+v*b)%D==0
        print(p,u,D.degree(),'coefficients of the original opposite ratio agree',flush=True)
