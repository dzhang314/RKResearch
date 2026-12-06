"""Two original prefix rank tests, now with an ordinary Gaussian at normalized label one."""
from pathlib import Path
from itertools import combinations,permutations
from collections import Counter
import runpy
from flint import nmod_mat,nmod_poly
d=runpy.run_path(str(Path(__file__).resolve().parent.parent/'erk12-late-surplus-one-adjoint-thirteen-resonant-positive-fixed-alignment/check.py'))
s,p,q,Z,solve,P,B,K,J,D0=(d[k] for k in ('s','p','q','Z','solve','P','B','K','J','D0'))
def aligned_pair(ss,h,a,b,E,A,T):
    val=lambda S,z:int(S(z))
    ka=q(val(K,h),val(B,h))
    vb=q(-A*(a-h)*val(B,a)-E*(1-h)*val(B,1),T*(b-h)*(b-2))
    chi=(ka*(b-2)*vb-q(E*(val(K,1)-ka*val(B,1))+A*(val(K,a)-ka*val(B,a)),T))%p
    C=q(4*(chi-val(J,b)-val(D0,b)*vb),5)
    assert C and len(set([0,1,2,h,a,b]))==6
    f=ss*Z*(132*(ss*Z)**5-330*(ss*Z)**4+300*(ss*Z)**3-120*(ss*Z)**2+20*(ss*Z)-1)
    sites=[1,2,h,a,b];us=[val(B,z) for z in sites[:-1]]+[(b-2)*vb%p]
    cs=[val(K,z) for z in sites[:-1]]+[chi]
    matrix=[[u,u*z,u*z*z,k,k*z] for z,u,k in zip(sites,us,cs)]
    last=solve(matrix,[0,0,0,0,1]);rows=[]
    for S,change in [(f,0),(K.integral(),-C*(Z+7)*q(1,4)),((Z*B).integral(),C*Z)]:
        coef=[x+y*change for x,y in zip(solve(matrix,[val(S,z)for z in sites]),last)]
        Q=coef[0]+Z*coef[1]+Z**2*coef[2];D=coef[3]+Z*coef[4]
        rows.append(((Z-2)*Q+D0*D,S-J*D))
    L,R=rows[0];div=Z*(Z-1)*(Z-2)**2*(Z-a)*(Z-h)
    fs=[]
    for l,r in rows[1:]:
        det=L*r-l*R
        f,rem=divmod(det,div)
        assert not rem and f.degree()==4
        fs.append(f)
    assert fs[0].gcd(fs[1]).is_one()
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
            vb=(g*ua+q(-E*(1-h)*ev(B,1),T*(b-h)*(b-2)))%p;ub=(b-2)*vb%p;cb=(slope*ub-q(E*(ev(K,1)-slope*ev(B,1))+A*(ca-slope*ua),T))%p
        else:
            ua=ev(B,a);ca=ev(K,a);vb=(g*ua+q(-E*(1-h)*ev(B,1),T*(b-h)*(b-2)))%p;ub=(b-2)*vb%p;uh=(h-2)*k%p
            if kind=='B':
                cb=(ev(J,b)+ev(D0,b)*vb)%p
                slope=q(E*ev(K,1)+A*ca+T*cb,E*ev(B,1)+A*ua+T*ub);ch=slope*uh%p
            else:
                ch=(ev(J,h)+ev(D0,h)*k)%p;slope=q(ch,uh)
                cb=(slope*ub-q(E*(ev(K,1)-slope*ev(B,1))+A*(ca-slope*ua),T))%p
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
            if ei==1:continue
            bi=3-ei-ai;scale=G[ei]
            for H in s['fixed'][1:]:
                aligned_pair(scale,q(red(H),scale),q(G[ai],scale),q(G[bi],scale),weights[ei],weights[ai],weights[bi]);n['pair']+=1
                for kind in ('A','B','C'):
                    solve_case(scale,q(red(H),scale),q(G[ai],scale),q(G[bi],scale),weights[ei],weights[ai],weights[bi],kind)
                    n[kind]+=1
    assert n=={'pair':120,'A':120,'B':120,'C':120}
    print('120 initial fixed/Gaussian pairs: a nonzero last-row discrepancy and two coprime residual quartics in every assignment.')
    print('All 360 other assignments: the twenty-eight joint-rank elimination polynomials attain full degree and have gcd one.')
if __name__=='__main__':main()
