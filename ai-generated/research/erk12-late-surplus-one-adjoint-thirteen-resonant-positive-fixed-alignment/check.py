"""Five-row interpolation; a common root of two characteristic-zero quartics is necessary."""
from pathlib import Path
import itertools,runpy
d=runpy.run_path(str(Path(__file__).resolve().parent.parent/'erk12-late-surplus-one-adjoint-solitary-offgauss-outer-prefix/check.py'))
s,p,q,Z,solve=(d[k]for k in ('s','p','ratio','T','solve'))
P=Z**2*(Z-2)*q(1,4);B=(Z-2)*P;K=-Z**2*(6*Z**2-23*Z+21)*q(1,12)
J=Z**3*(3*Z**2-15*Z+20)*q(1,48);D0=-(Z-2)*(Z+7)*q(1,4)
def test(ss,h,a,b,E,A,T):
    val=lambda S,z:int(S(z))
    ka=q(val(K,h),val(B,h))
    vb=q(-A*(a-h)*val(B,a),T*(b-h)*(b-2))
    chi=(ka*(b-2)*vb-q(q(E,3)+A*(val(K,a)-ka*val(B,a)),T))%p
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
def main():
    red=lambda u:int(s['red'](u)[0]);weights=(5,8,5);count=0
    for t in s['roots']:
        G=list(map(red,s['gauss'](t)))
        for ei,ai in itertools.permutations(range(3),2):
            bi=3-ei-ai;ss=q(G[ei],2)
            for H in s['fixed'][1:]:
                test(ss,q(red(H),ss),q(G[ai],ss),q(G[bi],ss),weights[ei],weights[ai],weights[bi])
                count+=1
    assert count==180
    print('180 positive-fixed assignments: nonzero original quartic discrepancy at the other Gaussian, invertible five-row matrix.')
    print('All 180 pairs of residual quartics are full-degree and coprime after removing the six structural collision factors.')
if __name__=='__main__':main()
