"""Six dirty clocks, mixed half: all local factors and all next cells; combines to the full multidirty exclusion."""
import itertools,runpy
from collections import Counter
from pathlib import Path
from math import prod
from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
u=runpy.run_path(str(Path(__file__).resolve().parent.parent/'erk12-late-surplus-one-adjoint-thirteen-six-dirty-half-exclusion/check.py'))
q=u['q'];f=q['up'];s=u['s'];p=u['p'];spec=u['spec'];R,a,b,k,G=u['R'],u['a'],u['b'],u['k'],u['G'];r=f['rat']
def main():
    rows=[[r(j+i+3)-(a+k)*r(j+i+2)+a*k*r(j+i+1) for j in range(3)] for i in (0,1)]
    P=s['cross'](*rows);L=[*G,a,b,k];D=[(P[2]*x+P[1])*x+P[0] for x in L]
    N={}
    for J in itertools.permutations(range(6),3):
        xx=[L[j] for j in J];nn=s['inlet'](*xx,*[D[j] for j in J])
        N[J]=f['crop'](nn,[b-z for z in [*G,a,k]])
        assert N[J].degrees()[1]==(0 if 4 not in J else 1 if J[2]==4 else 2)
    Fp=fmpz_mod_poly_ctx(p);ct=Counter()
    for wi in (3,5):
        w=L[wi];C=6*P[0]+4*P[1]*w+3*P[2]*w*w
        for kv in f['halfmod']:
            cl=f['poly'](spec(C,kv));assert cl.degree()==C.degrees()[0]==(4 if wi==3 else 2)
            assert cl.gcd(cl.derivative()).degree()==0
            # No chopping any modular factors: every irreducible factor and every embedding is represented.
            ns={J:q['co_in_b'](spec(z,kv)) for J,z in N.items()}
            pm=[f['poly'](spec(y,kv)) for y in P]
            for h,e in cl.factor()[1]:
                assert e==1;ct['places']+=1
                E=fq_default_ctx(modulus=Fp([int(c) for c in h]),var='v')
                B=fq_default_poly_ctx(E);ec=B.gen()
                def ev(poly):
                    y=E.zero()
                    for z in reversed(poly.coeffs()):y=y*E.gen()+E(int(z))
                    return y
                con=lambda x:B([E(int(x))])
                vals=[*[con(int(spec(g,kv).to_dict()[(0,0)])) for g in G],B([E.gen()]),ec,con(kv)];ww=vals[wi]
                pp=[B([ev(z)]) for z in pm];amp=[(pp[2]*x+pp[1])*x+pp[0] for x in vals]
                assert all(amp)
                I=[x*x*(pp[0]*pow(2,-1,p)+pp[1]*x*pow(3,-1,p)+pp[2]*x*x*pow(4,-1,p)) for x in vals]
                m4={J:u['four']([vals[j] for j in J],[amp[j] for j in J],[I[j] for j in J]) for J in itertools.combinations(range(6),4)}
                for J in itertools.permutations(range(6),3):
                    nn=B([ev(z) for z in ns[J]]);assert nn.degree()==N[J].degrees()[1]
                    if 4 not in J:assert nn.degree()==0;ct['unknown_absent']+=1
                    xx=[vals[j] for j in J];s1=sum(xx);s2=xx[0]*xx[1]+xx[1]*xx[2]+xx[2]*xx[0];s3=prod(xx)
                    h3=6*(pp[0]*s2+s3*pp[1])+4*(-pp[0]*s1+s3*pp[2])*ww+3*pp[0]*ww*ww
                    h4=f['u']['gates'](pp,xx)[1]
                    for j in set(range(6))-set(J):
                        z=nn.gcd(h4).gcd(m4[tuple(sorted([*J,j]))]);assert z.degree()==0;ct['fourth']+=1
                    z=nn.gcd(h3)
                    if z.degree()==0:ct['third_empty']+=1;continue
                    assert z.degree()==1 and J[2]==wi
                    th,sg,aa=xx;pr=th*sg;w1=-pp[0]*(th+sg)-pr*pp[1];w2=pp[0]-pr*pp[2]
                    coeff=[-aa*w1,w1-aa*w2,w2]
                    iw=lambda y:sum(coeff[j]*y**(j+2)*pow(j+2,-1,p) for j in range(3))
                    assert z.gcd(iw(vals[8-wi])).degree()==0;ct['nextclean']+=1
                    for j in set(range(6))-set(J):
                        J4=[*J,j];x4=[vals[n] for n in J4]
                        assert z.gcd(u['four'](x4,[amp[n] for n in J4],[iw(y) for y in x4])).degree()==0;ct['nextdirty']+=1
    assert ct==dict(places=90,unknown_absent=5400,fourth=32400,third_empty=10080,nextclean=720,nextdirty=2160),ct
    print('All 25 fixed pairs and both first-clean choices; degree 4 or 2 at all inputs, all 90 residue factors squarefree.')
    print('5,400 scalar inlets nonzero when the purely dirty unknown is absent; all other exact inlets preserve degree 1 or 2 in that clock.')
    print('32,400 fourth-dirty and 10,080 three-dirty alternatives excluded; 720 paired roots remain and fail every next cell.')
    print('720 next-clean and 2,160 next-dirty coprime tests. In the thirteen-clock minimal-donor chart, there is at most one dirty label.')
if __name__=='__main__':main()
