from pathlib import Path
import io,contextlib,runpy
import sympy as sp
from flint import nmod_poly,nmod_mat
here=Path(__file__).resolve().parent
with contextlib.redirect_stdout(io.StringIO()):
    engine=runpy.run_path(str(here/'../erk12-late-surplus-two-three-finite-inlet/check.py'))
test=engine['test']
def init():
    global pol,Gco
    base=(here/'../erk12-nineteen-protected-two-five-q-first-affine-zero-early-determinant/replay.py')
    with contextlib.redirect_stdout(io.StringIO()):ns=runpy.run_path(str(base))
    pol=ns['pks'];Gco=ns['co'];assert len(Gco)==460
def at(p,zval):
    X=nmod_poly([0,1],p);c=lambda k:X[1]*k;Z=c(zval)
    def obs(name,ind,R=c(0),T=c(0)):
        data=pol[name];pars=[Z,R,T,c(0)];n=max(m[ind] for m in data);a=[0]*(n+1)
        pw=[[pow(int(val),i,p) for i in range(max(m[l] for m in data)+1)] for l,val in enumerate(pars[:4])]
        for m,w in data.items():
            v=int(w)%p
            for l in range(4):
                if l!=ind:v=v*pw[l][m[l]]%p
            a[m[ind]]=(a[m[ind]]+v)%p
        return nmod_poly(a,p)
    f,g=obs('G4',1),obs('M135',1);h=f.gcd(g);assert (f.degree(),g.degree(),h.degree())==(4,85,1)
    R=-h[0]/h[1]
    f,g=obs('fr',2,R),obs('R3',2,R);h=f.gcd(g);assert (f.degree(),h.degree())==(5,1)
    T=-h[0]/h[1]
    f,g=obs('A2',3,R,T),obs('Zq',3,R,T);h=f.gcd(g);assert (f.degree(),g.degree(),h.degree())==(2,3,1);x0=-h[0]/h[1]
    V=test(p,Z,R,T,x0)
    early=[0]+[int(T*u) for u in (2,Z,R,x0,c(V[5]),c(V[6]))]
    return V,early

init()
p=1019;Z=651
g=nmod_poly(Gco,p)
assert g.degree()==459 and not g(Z) and g.derivative()(Z)
values,nodes=at(p,Z)
assert values==[651,94,1009,277,251,82,521,548,473,747,485]
assert nodes==[0,999,623,79,287,199,904]
params,n=engine['testgrid'](p,values[2],values[4],nodes)
assert params==[[576,823,476,0,1],[944,459,847,1],[0,240,467],[0,109,347]] and n==20
print('H459 mod 1019: z,r,t,x=651,94,1009,277; both fifth clean determinants 747,485; all 20 reverse grids excluded')
