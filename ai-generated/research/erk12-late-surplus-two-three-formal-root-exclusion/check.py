import io,contextlib,runpy
import sympy as sp
from flint import nmod_poly,nmod_mat
from pathlib import Path
here=Path(__file__).resolve().parent
with contextlib.redirect_stdout(io.StringIO()):
    engine=runpy.run_path(str(here/'../erk12-late-surplus-two-three-finite-inlet/check.py'))
test=engine['test']

def init():
    global pol,Gco
    with contextlib.redirect_stdout(io.StringIO()):old=runpy.run_path(str(here/'../erk12-nineteen-protected-two-five-q-first-affine-formal-D-root/replay.py'))
    pol=old['pks'];Gco=old['data'](old['fields'][284]);assert len(Gco)==285
def at(p,zval):
    X=nmod_poly([0,1],p);c=lambda k:X[1]*k;Z=c(zval)
    def obs(name,ind,R=c(0)):
        data=pol[name];pars=[Z,R,c(0),c(0)];n=max(m[ind] for m in data);a=[0]*(n+1)
        powv=[[pow(int(val),i,p) for i in range(max(m[l] for m in data)+1)] for l,val in enumerate(pars)]
        for m,w in data.items():
            v=int(w)%p
            for l in range(4):
                if l!=ind:v=v*powv[l][m[l]]%p
            a[m[ind]]=(a[m[ind]]+v)%p
        return nmod_poly(a,p)
    f,g=obs('G2',1),obs('PZ',1);h=f.gcd(g);assert f.degree()==2 and h.degree()==1
    R=-h[0]/h[1];x0=-obs('u',2,R)[0]/obs('l',2,R)[0]
    f,g=obs('fr',2,R),obs('C3',2,R);h=f.gcd(g);assert (f.degree(),h.degree())==(5,1)
    T=-h[0]/h[1]
    V=test(p,Z,R,T,x0)
    early=[0]+[int(T*u) for u in (2,Z,R,x0,c(V[5]),c(V[6]))]
    return V,early
init()
p=1009;Z=220
g=nmod_poly(Gco,p)
assert g.degree()==284 and not g(Z) and g.derivative()(Z)
values,nodes=at(p,Z)
assert values==[220,756,629,125,153,391,528,949,77,224,666]
assert nodes==[0,249,147,285,932,752,151]
params,n=engine['testgrid'](p,values[2],values[4],nodes)
assert params==[[203,721,536,0,1],[719,608,692,1],[0,950,892],[0,557,134]] and n==20
print('H284 mod 1009: z,r,t,x=220,756,629,125; both fifth clean determinants 224,666; all 20 reverse grids excluded')
