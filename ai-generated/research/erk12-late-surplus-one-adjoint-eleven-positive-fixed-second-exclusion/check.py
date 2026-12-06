"""Transfer exact scalar and cofactor tests to the eleven-clock resonance scales."""
from pathlib import Path
from itertools import permutations
from hashlib import sha256
import os,runpy

def joined(slug,digest):
    roots=[Path(__file__).resolve().parent.parent,*map(Path,filter(None,os.environ.get('RK_M5_INPUT_ROOTS','').split(os.pathsep)))]
    for root in roots:
        f=root/slug/'check.py'
        if f.is_file() and sha256((f.parent/'SHA256SUMS').read_bytes()).hexdigest()==digest:
            pin=next(s.split()[0] for s in (f.parent/'SHA256SUMS').read_text().splitlines() if s.split()[1]=='check.py')
            assert sha256(f.read_bytes()).hexdigest()==pin
            return runpy.run_path(str(f))
    raise FileNotFoundError('Pinned upstream checker missing: '+slug)
prefix='erk12-late-surplus-one-adjoint-'
a=joined(prefix+'twelve-minimal-donor-exclusion','4b9f0ce044844190a577a58131d1a855f4b3b42bfe093453bf3d115c8fc5055d')
b=joined(prefix+'twelve-fixed-cubic-rank-alternative','32e1366265d6f19e60b800a6f63cc065ff0c28135053002c4792c91673b4940c')
p,fixed,root15,iv,q,F,quadrature,compat=[a[k]for k in ('p','fixed','root15','iv','ratio','F','quadrature','compat')]
K,B,IJ,ev=[b[k]for k in ('K','B','IJ','ev')]
def main():
    from sympy import isprime
    assert isprime(p) and root15**2%p==15 and len(set([0,*fixed]))==7
    assert all(F(t)==0 for t in fixed[:-1]) and F(1)==1
    fifth=late=ends=triple=ww=early=nonres=spare=rank3=0
    for t in fixed[:-1]:
        G=[q(t*(1+j*root15*iv(5)),2)for j in (-1,0,1)];om=dict(zip(G,(5,8,5)))
        for s,e in ((iv(2),1),(G[1],t)):
            N=[*G,e];assert len(set([0,*G,*fixed]))==10
            if s not in fixed:
                for H in [0,*fixed]:
                    if H==e:continue
                    assert sum(om[x]*(x-H)*x*x*(x-e)**2 for x in G)%p;late+=1
            for H in fixed:
                if H==e or (s in fixed and H!=s):continue
                labels=[*N,H];assert len(set(labels))==5
                if H!=s:
                    for Y in fixed:
                        if Y in (e,H):continue
                        h=q(H,s);y=q(Y,s)
                        assert (h*(3*y*y-15*y+20)-y*(y-2)*(2*y-5))%p;ends+=1
                    for A,C in permutations([x for x in G if x!=s]):
                        assert compat(s,q(H,s),q(A,s),q(C,s),om[s],om[A],om[C])=='generic';rank3+=1
                for V in [x for x in G if x!=s]:
                    r=q(V,s)
                    xs=[q(z,s) for z in labels if z not in (e,V)]
                    D=lambda x:q(x-r,2-r)
                    qm=ev(xs,[q(F(s*x)-K(x)*3*F(e)*D(x),B(x)) for x in xs],r)
                    qt=ev(xs,[q(IJ(x)-K(x)*D(x),B(x)) for x in xs],r)
                    assert (F(V)*qt-IJ(r)*qm)%p;spare+=1
                for Y in fixed:
                    rho=quadrature(labels,Y)
                    for x in labels:assert (rho[x]==0)==(Y==t and x not in G);ww+=1
                    for P in [x for x in G if x!=s]:
                        h=q(P,s);y=q(Y,s)
                        I=lambda j:(Y**(j+5)*iv(j+5)-2*e*Y**(j+4)*iv(j+4)+e*e*Y**(j+3)*iv(j+3))%p
                        assert (I(1)-P*I(0))%p;early+=1
                        if Y!=e:
                            assert (h*(3*y*y-15*y+20)-y*(y-2)*(2*y-5))%p;nonres+=1
                        for A,C in permutations([x for x in labels if x not in(s,e,P)]):
                            assert compat(s,h,q(A,s),q(C,s),rho[s],rho[A],rho[C])=='generic';triple+=1
    assert (spare,late,ends,rank3,ww,early,nonres,triple)==(65,30,100,50,900,390,325,780)
    print('65 spare-label interpolations, 30 aligned means, 100 early endpoint tests and 50 rank-three systems exclude the two-cubic layouts.')
    print('900 exact scalar guards, 390 potential late-partner means, 325 endpoint tests and 780 anchored unit-gcd systems exclude the mixed triple.')
if __name__=='__main__':main()
