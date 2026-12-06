"""Fixed-field noncollision and symbolic normalized moment checks. No candidate tableaux assigned."""
from pathlib import Path
from collections import Counter
import runpy
import sympy as S

def main():
    base=Path(__file__).resolve().parent.parent
    chk=runpy.run_path(str(base/'erk12-late-surplus-one-adjoint-solitary-gauss-four-actives/check.py'))
    runpy.run_path(str(base/'erk12-late-surplus-one-adjoint-fifteen-clock-pole/check.py'))
    chk['census']()
    X,z,e,h,k=S.symbols('X z e h k');v=S.symbols('v')
    B=lambda x:x**2*(x-2)**2/4
    A=lambda x:x**2*(x-2)/4
    assert S.expand(z**4/4-z**3+z**2+(2-z)*v-(B(z)-(z-2)*v))==0
    assert S.cancel(1-(h-2)*k/((h-2)*k))==0
    a,b,c=(5-S.sqrt(15))/4,S.Rational(5,4),(5+S.sqrt(15))/4
    assert S.simplify((a+c)-2*b)==0 and S.simplify(B(a)-B(c))==0
    # Kill the varying e by one marked moment with factor z-2; the h fibre has only one class in this test.
    vb=S.simplify(-(5*(a-2)*A(a)+5*(c-2)*A(c))/(8*(b-2)))
    assert vb==S.Rational(25,256) and vb!=A(b)
    s=chk['s'];p=s['p'];red=lambda v:int(s['red'](v)[0])%p;inv=lambda u:pow(u%p,-1,p)
    fixed=set(map(red,s['fixed']));halves={(1-red(u)*inv(2))%p for u in s['roots']};ct=Counter()
    for t0 in s['roots']:
        t=red(t0);G=list(map(red,s['gauss'](t0)));known=fixed|halves|set(G)
        assert len(fixed)==7 and len(halves)==5 and len(known)==15
        for j in range(4):
            if j<3:
                E=G[j];ss=E*inv(2)%p;W=[w*gg**2*(gg-E)**2%p for w,gg in zip((5,8,5),G)]
                H=sum(gg*w for gg,w in zip(G,W))*inv(sum(W))%p
                assert H not in known and ss not in known and H!=ss
                ct['e Gaussian']+=1
            else:
                E=4*t*inv(5)%p;ss=E*inv(2)%p;H=G[1]
                assert E not in known and ss not in known and ss!=E
                ct['h Gaussian']+=1
            # Check the first-fixed necessary equation independently at all physical fixed abscissae.
            hn=H*inv(ss)%p
            for xx in fixed-{0}:
                zz=xx*inv(ss)%p
                residue=zz*(5*zz**2-24*zz+30)-2*hn*(3*zz**2-15*zz+20)
                assert (residue%p==0)==(xx==t)
                ct['fixed comparisons']+=1
    assert ct=={'e Gaussian':15,'h Gaussian':5,'fixed comparisons':120}
    print('The 15 resonant-Gaussian and five other-Gaussian aligned profiles each fix both noncatalogue abscissae; all differences tested are units at the common place.')
    print('In 120 independent first-fixed moment checks exactly the donor survives. The single-class midpoint would have cubic 25/256, different from its aligned value.')
if __name__=='__main__':main()
