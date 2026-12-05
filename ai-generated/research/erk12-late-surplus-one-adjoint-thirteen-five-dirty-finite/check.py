"""A guarded characteristic-zero plane-curve census, plus the exclusion where one mixed label is the known half."""
import itertools,runpy
from collections import Counter
from pathlib import Path
import sympy as S
from flint import nmod_mpoly_ctx,nmod_poly
from sympy.polys.rings import ring
src=runpy.run_path(str(Path(__file__).resolve().parent.parent/'erk12-late-surplus-one-adjoint-thirteen-five-dirty-variable/check.py'))
p=src['p'];y=S.Symbol('y');K=S.QQ.alg_field_from_poly(S.Poly(y*y-15,y),alias='g')
R,a,b=ring('a,b',K);rt=R(K.unit);assert not (rt*rt-15)
F=nmod_mpoly_ctx.get(['a','b'],p);rp=int(nmod_poly([-15,0,1],p).roots()[0][0])
def red(f):
    d={}
    for e,c in f.items():
        z=0
        for h in c.to_list():z=(z*rp+int(h.numerator)*pow(int(h.denominator)%p,-1,p))%p
        d[e]=z
    return F.from_dict(d)
def degree(f):return max(sum(exp) for exp in f)
def rat(n):return R(K(S.QQ(1,n)))
G=[(1+j*rt*rat(5))*rat(2) for j in (-1,0,1)]
def search():
    rows=[[rat(j+i+3)-(a+b)*rat(j+i+2)+a*b*rat(j+i+1) for j in range(3)] for i in (0,1)]
    P=src['cross'](*rows);L=G+[a,b];D=[(P[2]*x+P[1])*x+P[0] for x in L]
    guards=[a-b,*[x-g for x in (a,b) for g in G]]
    assert len({str(red(g)) for g in G})==3
    cnt=Counter();cap=[0,0]
    for J in itertools.permutations(range(5),3):
        xx=[L[j] for j in J];N=src['inlet'](*xx,*[D[j] for j in J]);assert N
        for g in guards:
            while True:
                n,r=N.div(g)
                if r:break
                N=n;cnt['removed']+=1
        M=red(N);dN=degree(N);assert M.total_degree()==dN
        s1=sum(xx);s2=xx[0]*xx[1]+xx[1]*xx[2]+xx[2]*xx[0];s3=xx[0]*xx[1]*xx[2]
        P0,P1,P2=P;Q0=P0*s2+s3*P1;Q1=-P0*s1+s3*P2;Q2=P0
        A,B,C=3*P2,4*P1,6*P0;D0,E,F0=3*Q2,4*Q1,6*Q0
        first=(A*F0-C*D0)**2-(A*E-B*D0)*(B*F0-C*E)
        fourth=2*s1*P0**2*P2+s2*P0*P1*P2-2*s3*P0*P2**2+s3*P1**2*P2+P0**2*P1
        for ix,H in enumerate((first,fourth)):
            mh=red(H);dH=degree(H);assert mh.total_degree()==dH and M.gcd(mh).total_degree()==0
            cap[ix]+=dN*dH;cnt['coprime']+=1
    assert cnt=={'removed':312,'coprime':120} and cap==[12916,9300],(cnt,cap)
    print('60 ordered first-three choices; 312 exact collision factor divisions, 120 coprime plane-curve pairs.')
    print('Affine Bezout caps on normalized ordered mixed-clock pairs: 12,916 (first clean), 9,300 (fourth dirty).')
def polynomial_identities():
    P,Q,U,s,t,u,w=S.symbols('P Q U s t u w')
    B=P*t+u*Q;C=-P*s+u*U
    M=S.Matrix([[P,Q,U],[P/2,Q/3,U/4],[B/2,C/3,P/4]])
    D=2*s*P*P*U+t*P*Q*U-2*u*P*U*U+u*Q*Q*U+P*P*Q
    assert not S.expand(24*M.det()+D)
    f=3*U*w*w+4*Q*w+6*P;g=3*P*w*w+4*C*w+6*B
    n=(3*U*6*B-6*P*3*P)**2-(3*U*4*C-4*Q*3*P)*(4*Q*6*B-6*P*4*C)
    assert not S.expand(S.resultant(f,g,w)-n)
def half():
    cnt=Counter()
    for t,u in itertools.product(src['roots'],repeat=2):
        tau=1-u*src['half'];gg=src['gauss'](t);v=src['X']
        cnt.update(src['test_parameter'](src['fit'](t,tau,v),[*gg,tau,v],[*src['fixed'],*gg,tau]))
    assert cnt=={'first_clean':1500,'fourth_dirty':3000}
    print('Known half mixed: all 1,500 first-clean and 3,000 fourth-dirty one-variable gcds are one.')
if __name__=='__main__':polynomial_identities();search();half()
