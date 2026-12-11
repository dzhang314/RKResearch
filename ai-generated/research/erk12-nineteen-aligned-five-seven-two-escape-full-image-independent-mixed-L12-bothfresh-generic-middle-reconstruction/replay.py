import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-zero-pool-both-repeat-no-cross-exit"))
import flint,itertools
from gates import Df
witness={'N':[1,7,9,3],'Hf':[11,4,6,1],'Hr':[0,12,12,1]}
pr=13;t0=7;u0=1;K=witness['N'][0]*pow(witness['N'][2],-1,pr)%pr
X=flint.nmod_poly([0,1],pr);D=Df(X);p0=2*t0%pr;q0=(1-2*u0)%pr
Hf=flint.nmod_poly(witness['Hf'],pr);Hr=flint.nmod_poly(witness['Hr'],pr)
F=X**2*(p0-X);G=K*(1-X)**2*(X-q0)
rows=[]
for V,H0,X0,v0 in [(F,Hf,p0,-4*t0**3),(G,Hr,q0,-4*K*u0**3)]:
    cols=[(V*X**j)%H0 for j in range(4)]+[(D*X**j)%H0 for j in range(2)]+[V*V%H0]
    rows.extend([[int(h[i])for h in cols]for i in range(3)])
    rows.append([v0*pow(X0,j,pr)%pr for j in range(4)]+[int(D(X0))*pow(X0,j,pr)%pr for j in range(2)]+[v0*v0%pr])
M=flint.nmod_mat([r[:-1]for r in rows],pr);A=flint.nmod_mat(rows,pr)

assert K==3 and A.tolist()==[[11,1,2,6,7,12,9],[4,9,10,3,9,9,7],[7,1,3,5,6,12,11],[6,6,6,6,1,1,10],[3,0,0,0,12,0,9],[0,3,0,3,7,6,0],[0,0,3,3,7,1,0],[1,12,1,12,7,6,1]]
assert M.rank()==6 and A.rank()==7
assert int(flint.nmod_mat([r[:-1]for r in rows[:6]],pr).det())==7
assert int(flint.nmod_mat(rows[:7],pr).det())==5
print('regular mod13 square gate: recovered rational K3, coefficient minor7, augmented minor5')
print('generic mixed L12 scalar and actual middle block guarded finite reconstruction')
