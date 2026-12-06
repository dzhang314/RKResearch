"""First truthful quadratures and guarded mixed-three-cubic eliminations."""
from itertools import permutations,combinations
from flint import nmod_poly
from sympy import symbols,expand,integrate,Rational as Q,isprime
p=10000019;fixed=[6975565,5512784,5000010,4487236,3024455,1];root15=4417259
iv=lambda x:pow(int(x)%p,-1,p);ratio=lambda x,y:int(x)*iv(y)%p
z=nmod_poly([0,1],p);one=z**0
F=lambda x:x*(132*x**5-330*x**4+300*x**3-120*x*x+20*x-1)%p
B=z*z*(z-2)**2*iv(4);J=B.integral()*ratio(5,4)
def quadrature(pts,Y):
    nn=z
    for a in pts:nn*=z-a
    result={}
    for a in pts:
        f=nn//(z-a);result[a]=ratio(f.integral()(Y),f(a))
    return result
def compat(s,h,a,b,ww,wa,wb):
    pts=[1,2,h,a,b];assert len(set([0,*pts]))==6
    G=(z-h)*B;S=J-ratio(5,4)*G;N=z*(z-1)*(z-2)*(z-h)*(z-a)
    cols=[[one*F(s*x) for x in pts],*[[one*int(f(x)) for x in pts] for f in (N.integral(),S.integral())]]
    ds=lambda M:[3*M[1]+(x-2)*(M[2]*iv(J(h))-3*M[1])*iv(h-2) for x in pts]
    if not ww and (not wa or not wb):
        assert bool(wa)^bool(wb)
        if wa:assert any(M[3]-ds(M)[3]*int(S(a)) for M in cols);return 'a'
        assert any(M[4]*ds(L)[4]-L[4]*ds(M)[4] for M,L in combinations(cols,2));return 'b'
    g1=int(G(1))
    if wb: ga=z;gb=-(ww*g1+wa*z)*iv(wb)
    else: assert wa and ww;ga=one*ratio(-ww*g1,wa);gb=z
    vs=[one*g1,one*0,one*0,ga,gb];L=[]
    for x in pts:
        f=z
        for y in pts:
            if y!=x:f*=z-y
        L.append((f*iv(f(x))).integral())
    cols.append([sum((v*int(f(x)) for f,v in zip(L,vs)),one*0) for x in pts])
    cofs=[];ms=[]
    for M in cols:
        d=ds(M)
        cofs.append((a-1)*g1*ga*M[4]+(1-b)*g1*gb*(M[3]-d[3]*int(S(a)))+(b-a)*ga*gb*(M[0]-d[0]*int(S(1))))
        ms.append(d[4])
    fs=[];caps=[]
    for i,j in combinations(range(4),2):
        f=ms[i]*cofs[j]-ms[j]*cofs[i];cap=ga.degree()+gb.degree()+int(j==3)
        if not ww:assert f%z==0;f//=z;cap-=1
        assert f.degree()<=cap;fs.append(f);caps.append(cap)
    g=fs[0]
    for f in fs[1:]:g=g.gcd(f)
    assert g.degree()==0 and any(f.degree()==c for f,c in zip(fs,caps))
    return 'generic'
def main():
    x,h,v,c=symbols('x h v c')
    u=(x-2)*v;b=x*x*(x-2)**2/4;j=5*integrate(b,x)/4
    s0=j-Q(5,4)*(x-h)*b;g=(x-h)*u;qq=c+(x+7)*u/4-5*g/4
    m1=x*x/2+2*v;m2=x**3/3+4*v/3;m3=x**4/4+(2-x)*v;m4=x**5/5+Q(4,5)*(c-(x*x-Q(2,3))*v)
    assert expand(qq-s0-Q(5,4)*(m4-(3+h)*m3+(2+3*h)*m2-2*h*m1))==0
    assert expand(48*integrate(s0,x)-x**3*(h*(3*x*x-15*x+20)-x*(x-2)*(2*x-5)))==0
    assert isprime(p) and root15**2%p==15 and len(set([0,*fixed]))==7
    assert all(F(t)==0 for t in fixed[:-1]) and F(1)==1
    early=weights=origin=0;counts=dict(generic=0,a=0,b=0)
    for t in fixed[:-1]:
        GG=[ratio(t*(1+j*root15*iv(5)),2) for j in (-1,0,1)]
        pairs=[(ratio(g,2),g) for g in GG]+[(a,2*a%p) for a in sorted(set(GG+fixed)-{GG[1],iv(2)})]
        assert len(pairs)==10
        for s,e in pairs:
            ns=[*GG,(s if e in GG else e)];om=dict(zip(ns,(5,8,5,0)))
            assert len(set([0,*ns,*fixed]))==11
            for P in [a for a in ns if a not in (s,e)]:
                h=ratio(P,s)
                for Y in fixed:
                    mom=lambda j:(Y**(j+5)*iv(j+5)-2*e*Y**(j+4)*iv(j+4)+e*e*Y**(j+3)*iv(j+3))%p
                    y=ratio(Y,s)
                    assert (mom(1)-P*mom(0))%p and (h*(3*y*y-15*y+20)-y*(y-2)*(2*y-5))%p
                    early+=1
            for H in fixed:
                if s in fixed and s!=H:continue
                nodes=[*ns,H]
                for Y in fixed:
                    rr=quadrature(nodes,Y)
                    for a in nodes:
                        assert (rr[a]==0)==(Y==t and a not in GG)
                        weights+=1
                    for P in [a for a in ns if a not in (s,e)]:
                        for A,C in permutations([a for a in nodes if a not in(s,e,P)]):
                            tag=compat(s,ratio(P,s),ratio(A,s),ratio(C,s),rr[s],rr[A],rr[C]);counts[tag]+=1
            if s in fixed:continue
            for Y in fixed:
                if Y==t:continue
                rr=quadrature([*ns,t],Y)
                for P,A in permutations([a for a in ns if a not in (s,e)]):
                    h=ratio(P,s);a=ratio(A,s);g1=ratio(1-h,4)
                    S=J-ratio(5,4)*(z-h)*B
                    w1=-(ratio(om[e],3)+om[P]*int(J(h)));w2=-(ratio(rr[e],3)+rr[P]*int(J(h)))
                    det=om[s]*rr[A]-om[A]*rr[s]
                    ps=ratio(w1*rr[A]-om[A]*w2,det);pa=ratio(om[s]*w2-rr[s]*w1,det)
                    r=ratio(int(S(1))-ps,g1)
                    D=lambda x:(3*F(e)+(x-2)*ratio(ratio(F(P),J(h))-3*F(e),h-2))%p
                    lam=ratio(F(s)-D(1)*ps,g1)
                    assert (r*(F(A)-D(a)*pa)-lam*a*(int(S(a))-pa))%p
                    origin+=1
    assert (early,weights,origin)==(750,5250,250) and counts==dict(generic=4140,a=180,b=180)
    print('The clean nodal identity holds symbolically. All 750 aligned-mean and early-truth tests are nonzero.')
    print('All 5250 scalar weights match genuine Gaussian zeros exactly; 4140 anchored unit-gcd systems and 180+180 zero-weight cases excluded.')
    print('All 250 changing-origin marker/two-quadrature systems have unit denominators and nonzero final identity.')
if __name__=='__main__':main()
