"""Joint six-row matrix: exact verification at a common place of the fixed coefficient field."""
from pathlib import Path
from itertools import combinations,permutations
from collections import Counter
import runpy
from flint import nmod_mat,nmod_poly
d=runpy.run_path(str(Path(__file__).resolve().parent.parent/'erk12-late-surplus-one-adjoint-thirteen-resonant-positive-fixed-alignment/check.py'))
s,p,q,Z,solve,P,B,K,J,D0=(d[k] for k in ('s','p','q','Z','solve','P','B','K','J','D0'))
def solve_case(scale,h,a,b,E,A,T,kind):
    ev=lambda f,x:int(f(x))
    y=scale*Z;F=y*(132*y**5-330*y**4+300*y**3-120*y**2+20*y-1)
    z0,w,l={'A':(h,a,b),'B':(a,b,h),'C':(a,h,b)}[kind]
    known=[1,2,h,a,b];den=Z*(Z-1)*(Z-2)*(Z-z0)
    assert len(set([0,*known]))==6
    # Multiplier for v_b in terms of u_a=(a-2)v_a, from the first donor mean.
    g=q(-A*(a-h),T*(b-h)*(b-2))
    polys=[B,Z*B,Z**2*B,K,Z*K,K.integral(),(Z*B).integral(),F]
    def coefficients(k):
        if kind=='A':
            ua=(a-2)*k%p;ca=(ev(J,a)+ev(D0,a)*k)%p
            uh=ev(B,h);ch=ev(K,h);slope=q(ch,uh)
            vb=g*ua%p;ub=(b-2)*vb%p;cb=(slope*ub-q(q(E,3)+A*(ca-slope*ua),T))%p
        else:
            ua=ev(B,a);ca=ev(K,a);vb=g*ua%p;ub=(b-2)*vb%p;uh=(h-2)*k%p
            if kind=='B':
                cb=(ev(J,b)+ev(D0,b)*vb)%p
                slope=q(q(E,3)+A*ca+T*cb,A*ua+T*ub);ch=slope*uh%p
            else:
                ch=(ev(J,h)+ev(D0,h)*k)%p;slope=q(ch,uh)
                cb=(slope*ub-q(q(E,3)+A*(ca-slope*ua),T))%p
        us=[ev(B,1),ev(B,2),uh,ua,ub];cs=[ev(K,1),ev(K,2),ch,ca,cb]
        li=known.index(l);c=q(4*(cs[li]-ev(J,l)-ev(D0,l)*q(us[li],l-2)),5)
        matrix=[]
        for z,u,v in zip(known,us,cs):
            row=[u,z*u,z*z*u,v,z*v,ev(polys[5],z),ev(polys[6],z),ev(F,z)]
            if z==l:row[5]-=q((w+7)*c,4);row[6]+=w*c
            if kind=='C' and z==b:row=[k*j for j in row]
            matrix.append(row)
        out=[]
        for idx,ids in enumerate([(0,1,2,3,4,7),*combinations(range(7),6)]):
            rows=[[r[j]for j in ids]for r in matrix]
            cof=[(-1)**(i+5)*int(nmod_mat([r[:i]+r[i+1:]for r in rows],p).det()) for i in range(6)]
            pol=sum(c*polys[j]for c,j in zip(cof,ids))
            reduced,rem=divmod(pol,den*(Z if idx else 1))
            assert not rem and reduced.degree()<=(1 if idx else 2)
            out.append([int(reduced[j])for j in range(3)])
        return out
    deg=1 if kind=='B' else 2
    grid=list(range(1,deg+2));vs=[coefficients(t)for t in grid];vand=[[t**i for i in range(deg+1)]for t in grid]
    coeff=[[nmod_poly(solve(vand,[v[i][j]for v in vs]),p)for j in range(3)]for i in range(8)]
    assert [[ev(c,7)for c in row]for row in coeff]==coefficients(7)
    c0,c1,c2=coeff[0];lines=[row[:2]for row in coeff[1:]]
    es=[a*d-c*b for (a,b),(c,d) in combinations(lines,2)]
    es.extend(c0*b**2-c1*a*b+c2*a**2 for a,b in lines)
    factor=Z-ev(P,w) if kind!='B' else nmod_poly([1],p)
    fs=[]
    for i,v in enumerate(es):
        f,rem=divmod(v,factor)
        assert not rem and f.degree()==(2 if i<21 else 3)*deg-factor.degree()
        fs.append(f)
    g=fs[0]
    for f in fs[1:]:g=g.gcd(f)
    assert g.is_one()
def main():
    red=lambda a:int(s['red'](a)[0]);weights=[5,8,5];n=Counter()
    for t in s['roots']:
        G=list(map(red,s['gauss'](t)))
        for ei,ai in permutations(range(3),2):
            bi=3-ei-ai;scale=q(G[ei],2)
            for H in s['fixed'][1:]:
                for kind in ('A','B','C'):
                    solve_case(scale,q(red(H),scale),q(G[ai],scale),q(G[bi],scale),weights[ei],weights[ai],weights[bi],kind)
                    n[kind]+=1
    assert list(n.values())==[180,180,180]
    print('A: 180 assignments, twenty-one cubic and seven quintic residuals each, full degree and joint gcd one.')
    print('B: 180 assignments, twenty-one quadratic and seven cubic resultants each, full degree and joint gcd one.')
    print('C: 180 assignments, twenty-one cubic and seven quintic residuals each, full degree and joint gcd one.')
if __name__=='__main__':main()
