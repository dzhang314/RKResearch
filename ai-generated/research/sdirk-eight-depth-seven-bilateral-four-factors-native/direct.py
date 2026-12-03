"""Independent d9 line restrictions from literal rooted factorials, not the expanded grid."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from flint import fmpq_poly as Q
import argparse,re

ap=argparse.ArgumentParser()
ap.add_argument('--repo',type=Path,default=Path(__file__).resolve().parents[3])
repo=ap.parse_args().repo.resolve()
R=repo/'ai-generated/research'
old=SourceFileLoader('literal_middle',str(R/'sdirk-eight-depth-seven-bilateral-thirteen-diagonals/direct.py')).load_module()
P=Q(old.lit.coeff['d9']);g=Q([0,1]);f=lambda x:Q(x)%P
leanRel='lean/RKCert/ReviewedNative/SDIRK8BilateralNinthData.lean'
sources=[Path(__file__).resolve().parents[2]/leanRel,repo/'ai-generated'/leanRel]
text=next(s for s in sources if s.is_file()).read_text()
zp=lambda n:Q(list(map(int,re.search('^def '+n+r' : ZP:=\[([-0-9,]+)\]',text,re.M)[1].split(','))))
den=lambda n:int(re.search('^def den'+n+r' : ℤ:=([0-9]+)',text,re.M)[1])
H,K=zp('h')/6,zp('k')/6
assert H+K==1
def cov(i,x,y):return f(old.cov(g,x,y,*old.roles[i]))
piv=f(cov(0,1,1)-cov(0,1,0)-cov(0,0,1)+cov(0,0,0))
assert f(piv*zp('invPivot'))==den('Pivot')!=0
for x in (0,1):
    for y in (0,1):
        assert f(piv*(Q(x)-H)*(Q(y)-K))==cov(0,x,y)
print('literal rooted bilinear: all four corners and the whole d9 pivot inverse match')

def coeffs(v):return [v[0],f((v[1]-v[2])/2),f((v[2]+v[1])/2-v[0])]
for side,axis in [(0,'First'),(1,'Second')]:
    rows=[]
    for j in (3,4):
        v=[cov(j,H,u) if side==0 else cov(j,u,K) for u in (0,1,-1)]
        r=coeffs(v);assert r[2]==0
        rows.append(r)
    a,b=rows
    d=f(36**2*(a[0]*b[1]-b[0]*a[1]))
    assert f(d*zp('inv'+axis))==den(axis)!=0
    print('literal rooted',axis,'line: both quadratic coefficients vanish, transverse affine determinant inverse matches')
print('all reductions are in Q[g]/d9; the shared intersection of the two lines is included')
