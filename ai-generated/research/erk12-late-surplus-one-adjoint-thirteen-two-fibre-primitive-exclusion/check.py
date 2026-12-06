"""Full-degree characteristic-zero rank witnesses at the common fixed-field place."""
from pathlib import Path
from collections import Counter
from hashlib import sha256
import itertools,runpy
from flint import nmod_poly
old=runpy.run_path(str(Path(__file__).resolve().parent.parent/'erk12-late-surplus-one-adjoint-solitary-gauss-four-actives/check.py'))
s,p=old['s'],old['p'];X=nmod_poly([0,1],p)
def ratio(x,y):return int(x)*pow(int(y)%p,-1,p)%p
def det4(M):
    return sum((-1)**sum(pi[i]>pi[j] for i in range(4) for j in range(i+1,4))*
               M[0][pi[0]]*M[1][pi[1]]*M[2][pi[2]]*M[3][pi[3]]
               for pi in itertools.permutations(range(4)))%p
def cof(M):return [(-1)**i*det4([row[:i]+row[i+1:] for row in M])%p for i in range(5)]
def dot(a,b):return sum(x*y for x,y in zip(a,b))%p
def main():
    ct=Counter();out=[];red=lambda v:int(s['red'](v)[0])%p
    F=lambda u:u*(132*u**5-330*u**4+300*u**3-120*u*u+20*u-1)%p
    for t0 in s['roots']:
        t=red(t0);G=list(map(red,s['gauss'](t0)))
        for j in range(4):
            if j<3:
                E=G[j];a,c=[gg for gg in G if gg!=E]
                w=[om*gg**2*(gg-E)**2%p for gg,om in zip(G,(5,8,5))]
                H=ratio(dot(G,w),sum(w))
            else:E=ratio(4*t,5);H=G[1];a,c=G[0],G[2]
            ss=ratio(E,2);raw=[ss,E,H,a,c];xs=[ratio(u,ss) for u in raw];h=xs[2]
            assert len(set([0,*xs]))==6
            omega=[(5,8,5)[G.index(u)] if u in G else 0 for u in raw]
            S=(X-h)*X**2*(X-2)**2*ratio(1,4);g=[int(S(x)) for x in xs]
            def read(poly):return [int(poly(x)) for x in xs]
            # The j-th column integrates the Lagrange basis function equal to one only at xs[j].
            cols=[]
            for a in xs:
                q=X*ratio(1,a)
                for b in xs:
                    if b!=a:q*=(X-b)*ratio(1,a-b)
                assert [int(q(x)) for x in xs]==[int(x==a) for x in xs] and q[0]==0
                cols.append(read(q.integral()))
            Ig=read(S.integral())
            assert [dot(row,g) for row in zip(*cols)]==Ig
            M=[g,[x*y%p for x,y in zip(xs,g)],[F(x) for x in raw],Ig]
            ell=cof(M);assert any(ell) and not any(dot(r,ell) for r in M)
            N=[ell,[x*l%p for x,l in zip(xs,ell)],[dot(ell,col) for col in cols],omega]
            rr=cof(N);assert any(rr) and not any(dot(r,g) for r in N)
            ct[j]+=1;out.append(f'{t} {j} '+','.join(map(str,ell+rr)))
    assert list(ct.values())==[5,5,5,5]
    print('All 20 assignments have five distinct nonzero labels with unit interpolation denominators.')
    print('Both four-by-five matrices have nonzero maximal minors in each assignment (40 rank-four certificates).')
    print('The common kernel for the two Gaussian-mean-zero fifth-grade values can have dimension at most one.')
    print('Ordered common-place cofactor fingerprint:',sha256(('\n'.join(out)+'\n').encode()).hexdigest())
if __name__=='__main__':main()
