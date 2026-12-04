#!/usr/bin/env python3
"""Original four-field certificate for a zero shared root; no uncontrolled projective lift."""
from pathlib import Path
from math import factorial
import importlib.util
import flint

def sibling(name):
    pa=Path(__file__).resolve().parent.parent/name/'check.py'
    spec=importlib.util.spec_from_file_location('source_'+name.replace('-','_'),pa)
    m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m

def D5(X):return 132*X**5-330*X**4+300*X**3-120*X*X+20*X-1

def factors(dat):
    cc=flint.fmpz_mpoly_ctx.get(('z','r','t','x'),'lex');z,r,t,x=cc.gens()
    f=cc.from_dict(dat['fr']).resultant(cc.from_dict(dat['R3']),'r');f=f//f.content()
    N=f//(z**29*(z-2)**17);assert f==N*z**29*(z-2)**17 and N.degrees()==(149,0,125,0)
    S=(z**3*(3*z*z-15*z+20)*D5(2*t)-16*D5(z*t))//(z-2)
    assert S*(z-2)==z**3*(3*z*z-15*z+20)*D5(2*t)-16*D5(z*t)
    facts=N.factor()[1];fields={};parts={}
    for F,m in facts:
        if F in [z-3,3*z-5,9*z*z-46*z+60]:
            assert m==6;parts[str(F)]=int(m);continue
        a,b,nt,xx=F.degrees()
        assert not b and not xx and (a,nt) in [(26,10),(81,85),(3,5)]
        assert m==(6 if a==3 else 1)
        ff=S.resultant(F,'z');ff=ff//ff.content();dd=ff.to_dict()
        h=flint.fmpz_poly([dd.get((0,0,j,0),0) for j in range(ff.degrees()[2]+1)])
        ffactors=h.factor()[1];degrees=sorted((hh.degree(),int(e)) for hh,e in ffactors)
        assert degrees=={26:[(1,1),(4,1),(145,1)],81:[(1,26),(4,3),(512,1)],3:[(25,1)]}[a]
        parts[(a,nt)]=degrees
        for hh,ee in ffactors:
            if hh.degree()==1:assert hh==flint.fmpz_poly([0,1])
            if hh.degree() in fields:assert fields[hh.degree()]==hh
            fields[hh.degree()]=hh
    assert len(parts)==6 and len(fields)==5
    ts=flint.fmpz_poly([0,1]);H=fields[4];assert H==528*ts**4-528*ts**3+180*ts*ts-24*ts+1
    v={}
    for (i,_,j,_),s in S.to_dict().items():v[j]=v.get(j,0)+int(s)*2**i
    assert flint.fmpz_poly([v.get(j,0) for j in range(max(v)+1)])==-320*ts*H
    print('characteristic-zero factors: at bidegrees (26,10), (81,85), (3,5) the nonzero scale-field degrees are 4/145, 4/512, 25')
    return S.to_dict(),N.to_dict(),fields

def place(deg,mod,fields,S,N,dat):
    p=109;h=flint.nmod_poly(mod,p);H=flint.nmod_poly([int(a)%p for a in fields[deg].coeffs()],p)
    assert H.degree()==deg and h.factor()[1]==[(h,1)] and not H%h and H.derivative().gcd(h).degree()==0
    ff=flint.fq_default_ctx(modulus=flint.fmpz_mod_poly_ctx(p)(mod),fq_type='FQ_NMOD')
    cc=flint.fq_default_poly_ctx(ff);X=cc.gen();t=ff.gen();one=ff.one();zero=ff.zero()
    def spec(a,ind,vals):
        ma=[max(k[j] for k in a) for j in range(4)];pv=[[one] for j in range(4)]
        for j in vals:
            for u in range(ma[j]):pv[j].append(pv[j][-1]*vals[j])
        vs=[zero]*(ma[ind]+1)
        for k,s in a.items():
            u=ff(int(s)%p)
            for j in range(4):
                if j!=ind and k[j]:u*=pv[j][k[j]]
            vs[k[ind]]+=u
        return cc(vs)
    sg=spec(S,0,{2:t});assert sg.degree()==4
    if deg==4:
        sg,rem=divmod(sg,X-2);assert not rem and sg.degree()==3
    g=sg.gcd(spec(N,0,{2:t}))
    if deg==4:
        assert g.degree()==0
        print('degree 4: z=2 deflated in characteristic zero; degree-three remaining marker and original N have gcd 1');return
    assert g.degree()==1;z=-g[0]/g[1]
    obs=lambda key,i,vals:spec(dat[key],i,vals)
    fr=obs('fr',1,{0:z,2:t});R3=obs('R3',1,{0:z,2:t});MM=obs('M',1,{0:z})
    n=fr.gcd(R3).gcd(MM)
    dd=(fr.degree(),R3.degree(),MM.degree())
    if deg in (25,145):
        assert dd==({25:(3,16,85),145:(4,18,85)}[deg]) and n.degree()==0
        print('degree',str(deg)+': original r-degrees',','.join(map(str,dd))+'; unit M135 leader and three-way gcd 1');return
    assert deg==512 and dd==(4,18,85) and n.degree()==1;r=-n[0]/n[1]
    A=obs('A',3,{0:z,1:r,2:t});Z=obs('Zq',3,{0:z,1:r,2:t})
    assert (A.degree(),Z.degree())==(2,3);n=A.gcd(Z);assert n.degree()==1;x=-n[0]/n[1]
    assert [z,r,t,x]==[30,10,61,99]
    # True grade-six clean advance from a grade-five input zero through physical 10.
    Pz=3*z*z-15*z+20;ls=D5(2*t);lam=(8*D5(z*t)/(z**2*Pz)-ls)/(z-2)
    assert lam==14 and ls==2*lam
    W=-2*D5(t*X)*(3*lam).inverse() # polynomial continuation, used only off the nonterminal origin
    J=lambda q:cc([zero]+[v*pow(i+1,-1,p) for i,v in enumerate(q.coeffs())])
    Kr=X*(X-2)*(X-z);Er=(X-1)*Kr;E=(X-r)*Er;Br=J(Er);B1=J(X*Er)
    S5=-(X*(z-2)**2+z**2-7*z+12)*Pz.inverse();D=S5+(3+z+r)*ff(5).inverse();Bs=B1+(5*S5+3+z)*Br
    M=W-5*Br;mr,mx=M(r),M(x);assert [mr,E(x),D(r),D(x)]==[35,101,13,54]
    Cstar=Kr(r)**2/(2*mr);V=r+r*(r-1)*(2*z+1-3*r-5*Cstar)
    tau=V*(r-2)*(r-z)/mr;Ps=-Kr*Kr.derivative()-5*Cstar*Er
    delta=(Ps(x)-tau*(mx-5*E(x)))/E(x);psi=Cstar-(X-r)*tau-delta*D
    yy,rem=divmod(psi*M-Kr*Kr*ff(2).inverse()-delta*Bs,(X-2)*(X-z)*(X-r)*(X-x))
    assert not rem and yy==cc([40,91,46])
    # The genuine zero first-stage reading differs from the continued D5(0)=-1.
    B=(X-2*t)*(X-z*t)*(X-r*t)*(X-x*t)
    m=lambda Q,j:sum((u*(factorial(i)*factorial(j)*pow(factorial(i+j+1),-1,p)%p) for i,u in enumerate(Q.coeffs())),zero)
    s=[cc([m(X*B,j),-t*(m(B,j)-B(0)/ff(42))]) for j in range(2,7)]
    scales=[1,3,8,20];u=[b*ff(h).inverse() for b,h in zip(s,scales)];v=[b*ff(h).inverse() for b,h in zip(s[1:],scales)]
    P=lambda i,j:u[i]*v[j]-u[j]*v[i]
    a,b,c=P(2,3),-P(1,3),P(1,2);e,f,g=P(1,2)+P(0,3),-P(0,2),P(0,1)
    chow=a*(e*g-f*f)-b*(b*g-f*c)+c*(b*f-e*c)
    assert chow==cc([70,43,27,60,27,30,105]) and yy.gcd(chow).degree()==0
    print('degree 512: (z,r,t,x)=(30,10,61,99); stage-11 quadratic [40,91,46], degree-six determinant [70,43,27,60,27,30,105], gcd 1')

def main():
    sibling('erk12-late-surplus-two-three-unmarked-shared-complete').symbolic()
    dat=sibling('erk12-late-surplus-two-three-z3-row-rank').original_polynomials()
    S,N,H=factors(dat)
    for d,m in [(4,[69,1]),(25,[33,25,1]),(145,[70,93,1]),(512,[48,1])]:place(d,m,H,S,N,dat)
    print('shared origin impossible, whether active or inactive, on the specified (2,3) chart')
if __name__=='__main__':main()
