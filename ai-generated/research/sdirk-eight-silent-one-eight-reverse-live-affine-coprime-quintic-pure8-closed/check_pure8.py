"""Affine-coprime pure quintic at physically silent eighth, complete replay."""
from front_model import *
from fivepeg import factors,mod,mod2,read,alternant
from flint import nmod_poly,nmod_mpoly_ctx,fmpz,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx

H0=u**3-4*u*u-u+2
P0,T0,U0=1031,279,316

@lru_cache(None)
def data(front):
    Q4,(A,B,Q0,Q1)=front_model(front)
    x=1-g; c=x-g*u; k=1+2*u-u*u
    S=ev(L5,x); P=ev(L5,c)
    Qx=red(Q0+Q1*x); Qc=red(Q0+Q1*c)
    Q=red(2*P*Qx-k*S*Qc)%H0
    assert Q.degrees()==(1,11,2,0)
    return Q,Q4,(A,B,Q0,Q1)

def reduce_q(A):
    d={}
    for (i,j,k,l),z in A.to_dict().items():
        assert l==0
        d[j]=(d.get(j,0)+mod(z,P0)*pow(T0,i,P0)*pow(U0,k,P0))%P0
    return nmod_poly([d.get(j,0) for j in range(A.degrees()[1]+1)],P0)

def check_front(front):
    G,Q4,carry=data(front)
    gm=reduce_q(G)
    assert gm.degree()==G.degrees()[1]==11 and gm[0]!=0
    mf=factors(gm)
    C=nmod_mpoly_ctx.get(('gamma','u','s'),P0,ordering='lex')
    jj,*zz=map(lambda F:mod2(F,P0,T0,C),(Q4,*carry))
    count=[]
    for f,e in mf:
        assert e==1
        K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(P0)([int(x) for x in f.coeffs()]),var='g')
        W=fq_default_poly_ctx(K); g=K.gen(); z=K(0)
        val=lambda A:read(K,W,A,2,g,z,z)[0]
        a,b,q0,q1=map(val,zz)
        a*=g;b*=g
        x=1-g;c=x-g*U0
        J=read(K,W,jj,2,g,z,z)
        assert J.degree()==3
        D=alternant(K,W,[a,b,c,x],g*W.gen(),q0,q1)
        assert J.gcd(D)==1
        count.append(f.degree())
    print('actual silent8,',front,': gamma degree 11, full fields',sorted(count),
          ', full literal fourth cubic coprime to 5-peg signed divided determinant',flush=True)
    return sorted(count)

if __name__=='__main__':
    assert fmpz(P0).is_prime() and (2*T0*T0-1)%P0==0 and (4*T0)%P0!=0
    H=P([2,-1,-4,1])
    assert [(p.degree(),e) for p,e in H.factor()[1]]==[(3,1)]
    h=nmod_poly([2,-1%P0,-4%P0,1],P0)
    assert h(U0)==0 and h.derivative()(U0)!=0
    assert check_front('star')==[1,4,6]
    assert check_front('arithmetic')==[1,1,2,3,4]
    print('both pure-L5 affine-coprime actual-silent-eighth fronts excluded')
