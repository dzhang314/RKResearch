#!/usr/bin/env python3
"""Check the two physical calibration anchors, without substituting a pole continuation for a reading."""
from pathlib import Path
from math import factorial
import importlib.util
import flint
def D5(X):return 132*X**5-330*X**4+300*X**3-120*X**2+20*X-1
def det(m):
    a,b,c=m[0];d,e,f=m[1];g,h,i=m[2]
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
def checks(name,p,xi,dat,N):
    cc=flint.nmod_mpoly_ctx.get(('z','r','t','x'),p,'lex');z,r,_,x=cc.gens()
    first=(name=='2t');scale=xi*pow(2,-1,p)%p if first else xi
    def subst(data):
        nt=max(m[2] for m in data);out={}
        for m,v in data.items():
            w=(m[0]+(0 if first else nt-m[2]),m[1],0,m[3])
            out[w]=(out.get(w,0)+int(v)*pow(scale,m[2],p))%p
        return cc.from_dict(out)
    def uni(f):
        d=f.to_dict();assert all(m[1:]==(0,0,0) for m in d)
        return flint.nmod_poly([int(d.get((i,0,0,0),0)) for i in range(f.degrees()[0]+1)],p)
    X=flint.nmod_poly([0,1],p);F=X*D5(X);base,rem=divmod(F,X-xi);assert not rem
    fp=int(F.derivative()(xi));P=3*z*z-15*z+20
    if first:
        den=z*z*P*(z-2);num=16*D5(z*scale)-fp*den
        labels=[(0,1),(z*scale,1),(r*scale,1),(x*scale,1)]
    else:
        den=8*(z-2)*z*z
        num=-P*sum(c*pow(2*xi,i,p)*z**(5-i) for i,c in enumerate([-1,20,-120,300,-330,132]))-fp*den
        labels=[(0,1),(2*xi,z),(r*xi,z),(x*xi,z)]
    # The scaled hull is the product of these (l X-a), exactly, not an interpolated reading.
    B=[cc.constant(1)]
    for a,l in labels:
        q=[cc.constant(0)]*(len(B)+1)
        for i,b in enumerate(B):q[i]-=a*b;q[i+1]+=l*b
        B=q
    val=sum((a*pow(xi,i,p) for i,a in enumerate(B)),cc.constant(0))
    mon=lambda j,i:factorial(j)*factorial(i)*pow(factorial(i+j+1),-1,p)%p
    fr,A,Zq=map(lambda name:subst(dat[name]),['fr','A','Zq'])
    v=uni(subst(N))
    if first:
        assert v.degree()==149 and v[0] and v(2)
    else:
        assert v.degree()==265 and v[55] and not v.truncate(55);v=v//X**55
    for orient in [1,2]:
        d=(1-xi)*pow(orient,-1,p)%p;u={3:3*d,4:8*d*d,5:20*d**3}
        ell=lambda f,j,b:sum(a*(mon(j,i+b)-u[j]*mon(2,i+b)) for i,a in enumerate(f))
        M=[[ell(B,j,i) for i in range(3)] for j in [3,4,5]]
        a=[ell([int(j) for j in base.coeffs()],k,0)%p for k in [3,4,5]]
        # det(num*M + den*a*h^T)/num^2 = num*det(M)+den*sum_j h_j det(M with col j replaced by a).
        D=num*det(M)
        for j in range(3):
            Mj=[[a[k] if i==j else M[k][i] for i in range(3)] for k in range(3)]
            D+=den*val*pow(xi,j,p)*det(Mj)
        assert D.degrees()[1]==D.degrees()[3]==3 and fr.degrees()[1]==4
        Us=[]
        for q,m in [(A,2),(Zq,3)]:
            assert q.degrees()[3]==m
            K=q.resultant(D,'x');assert K.degrees()[1]==18
            Us.append(uni(fr.resultant(K,'r')))
        assert Us[0].gcd(Us[1]).gcd(v).degree()==0
        print(name,p,xi,('half' if orient==1 else 'double'),'three univariate degrees',Us[0].degree(),Us[1].degree(),v.degree(),'gcd 1')
def main():
    f=Path(__file__).resolve().parent.parent/'erk12-late-surplus-two-three-z3-row-rank'/'check.py'
    spec=importlib.util.spec_from_file_location('inlet',f);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);data=m.original_polynomials()
    cc=flint.fmpz_mpoly_ctx.get(('z','r','t','x'),'lex');z,r,t,x=cc.gens()
    fr,h=map(lambda n:cc.from_dict(data[n]),['fr','R3']);raw=fr.resultant(h,'r');a=raw.content()
    N=(raw//a)//(z**29*(z-2)**17);assert raw==a*z**29*(z-2)**17*N
    D=N.to_dict()
    assert N.degrees()==(149,0,125,0) and (min(m[0]+125-m[2] for m in D),max(m[0]+125-m[2] for m in D))==(55,265)
    X=flint.fmpz_poly([0,1]);h=66*X**4-132*X**3+84*X**2-18*X+1;assert D5(X)==(2*X-1)*h and h.factor()[1]==[(h,1)]
    hm=flint.nmod_poly([1,-18,84,-132,66],109);assert not hm(71) and hm.derivative()(71)
    for name in ['2t','zt']:
        for p,xi in [(107,54),(109,71)]:checks(name,p,xi,data,D)
    print('both distinct nonzero early calibration anchors excluded for the active shared half and double')
if __name__=='__main__':main()
