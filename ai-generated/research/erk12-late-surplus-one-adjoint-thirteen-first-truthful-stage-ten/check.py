"""Original four-location quadrature and the scalarized fifth-grade defect; no assumption on the unknown scale."""
from itertools import permutations
from pathlib import Path
import runpy
d=runpy.run_path(str(Path(__file__).resolve().parent.parent/'erk12-late-surplus-one-adjoint-thirteen-resonant-positive-fixed-alignment/check.py'))
s,p,q,Z,B=(d[k]for k in ('s','p','q','Z','B'))
def main():
    red=lambda v:int(s['red'](v)[0]);ny=nc=0
    for t in s['roots']:
        G=list(map(red,s['gauss'](t)))
        for Y in map(red,s['fixed'][1:]):
            for i in (0,2):
                y=q(Y,G[i]);integ=lambda S:int(S.integral()(y))
                h=(2*q(integ(Z*B),integ(B))-y)%p
                n=Z*(Z-1)*(Z-2)*(Z-h);w=q(integ(Z*n),integ(n))
                others=[q(z,G[i])for j,z in enumerate(G) if j!=i]
                assert len(set((0,1,2,h,w)))==5 and not set(others)&{h,w}
                ny+=1
            for H,W in permutations(G,2):
                a,b=q(H,Y),q(W,Y)
                f,rem=divmod(2*(Z*B).integral()-(a+1)*Z*B.integral(),Z**4)
                assert not rem
                k=Z*(Z-a)*(Z-b);m=lambda i:int(((Z**i)*k).integral()(1))
                n=Z**2*m(2)-3*Z*m(1)+2*m(0)
                assert f.degree()==2 and n.degree()==2 and f.gcd(n).is_one()
                nc+=1
    assert (ny,nc)==(60,180)
    print('60 Gaussian-first endpoints: both recovered clock denominators are units; neither position can supply the needed remaining Gaussian.')
    print('180 free-scale ordered Gaussian pairs: the original centered-defect and nodal quadratics both have full degree and are coprime.')
if __name__=='__main__':main()
