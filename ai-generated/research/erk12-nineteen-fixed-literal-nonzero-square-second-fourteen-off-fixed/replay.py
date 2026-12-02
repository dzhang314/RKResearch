"""Fixed rank-four generalized-eigenline and true pure reciprocal tests."""
from fractions import Fraction as Q
from itertools import permutations
from importlib.util import module_from_spec,spec_from_file_location
from pathlib import Path
from math import prod
from flint import nmod_poly,fq_default_ctx,fmpz_mod_poly_ctx
import sys
sys.dont_write_bytecode=True
source=(Path(__file__).resolve().parents[1]
        /"erk12-nineteen-quiet-complementary-packed-donors"/"replay.py")
spec=spec_from_file_location('packed_donors',source);A=module_from_spec(spec);spec.loader.exec_module(A)
A.SPLITS.update({1013:(347,468,507,546,667),1549:(238,392,775,1158,1312)})
perms=[(p,(-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))) for p in permutations(range(4))]
def det4(M):
    return sum(s*prod(M[i][j] for i,j in enumerate(p)) for p,s in perms)
def kernel1(M):
    M=[r[:] for r in M]
    cols=[]
    for c in range(4):
        l=len(cols)
        j=next((j for j in range(l,4) if M[j][c]!=0),None)
        if j is None: continue
        M[l],M[j]=M[j],M[l]
        div=M[l][c].inverse()
        M[l]=[a*div for a in M[l]]
        for j in range(4):
            if j==l:continue
            m=M[j][c]
            M[j]=[a-m*b for a,b in zip(M[j],M[l])]
        cols.append(c)
    if len(cols)!=3:return None
    f=next(i for i in range(4) if i not in cols)
    v=[0]*4;v[f]=1
    for i,c in enumerate(cols):v[c]=-M[i][f]
    return v

def check(prime, expected):
    roots,cards,f,_=A.fixed(prime)
    Fp=A.derivative(A.F)
    om={a:A.ev(A.J(cards[a]),1) for a in roots}
    rows=[]
    for x,y in permutations(roots,2):
        ss=[a for a in roots if a!=x]
        K={}
        for a in ss:
            JP=A.J(A.divlin(A.F,a))
            K[a]=A.unit(A.ev(JP,y)/f[y]-A.ev(JP,x)/f[x],prime)
        cols=[]
        for r in ss:
            b=A.interp(ss,[Q(int(a==r),r*K[r]) for a in ss],prime)
            B=[0,0]+A.mul_lin(b,x)
            JB=A.J(B)
            cols.append([A.md(K[a]*(A.ev(JB,a)-f[a]*A.ev(JB,x)/f[x])/(a*(a-x)),prime) for a in ss])
        coef=[A.md(K[a]*f[a]*(a-x)/A.ev(Fp,a),prime) for a in ss]
        T=nmod_poly([0,1],prime);con=lambda a:nmod_poly([a],prime)
        Mat=[[con(cols[j][i]) - (ss[i]*T if i==j else con(0)) for j in range(4)] for i in range(4)]
        for c,d in permutations([a for a in ss if a!=y],2):
            g_c=om[c]*(1-c)**2*(Q(1-c,1-d)-Q(3,2))
            g_d=-om[d]*(1-d)**2/2
            el=[(g_c if a==c else -g_d if a==d else 0)*A.ev(Fp,a)/K[a] for a in ss]
            O=[[con(A.md(a,prime)) for a in el]]
            for _ in range(3):O.append([sum(O[-1][i]*Mat[i][j] for i in range(4)) for j in range(4)])
            R=det4(O)
            assert R.degree()==4
            num=1
            for ftr,m in R.factor()[1]:
                d0=ftr.degree()
                if d0==1:
                    field=fq_default_ctx(prime,1,'q');v=field(-int(ftr[0])*pow(int(ftr[1]),-1,prime))
                else:
                    field=fq_default_ctx(modulus=fmpz_mod_poly_ctx(prime)([int(q) for q in ftr.coeffs()]),var='q')
                    v=field.gen()
                ev=lambda p:sum(field(int(a))*v**j for j,a in enumerate(p.coeffs()))
                vec=kernel1([[ev(a) for a in row] for row in O])
                assert vec is not None
                q=sum(coef[i]*prod(vec[j] for j in range(4) if j!=i) for i in range(4))
                assert q!=0
                norm=q**((prime**d0-1)//(prime-1))
                digits=norm.to_list()
                assert digits[0] and all(a==0 for a in digits[1:])
                num=num*int(digits[0])%prime
            rows.append((int(R.leading_coefficient()),num))
    got=tuple(prod(x)%prime for x in zip(*rows))
    assert len(rows)==120 and got==expected
    print(f"120 degree-four actual off-fixed orientations: {got} mod {prime}")


if __name__=="__main__":
    check(1013,(569,367))
    check(1549,(1486,1166))
