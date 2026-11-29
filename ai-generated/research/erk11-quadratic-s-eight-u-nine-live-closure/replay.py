"""Whole large-cross real ERK11 census: exact CRT, roots, guards and strict reads."""
from collections import Counter
from itertools import combinations
from pathlib import Path
from time import monotonic
import argparse
import resource
import runpy
import sys
from flint import fmpq_mpoly_ctx, fmpq_poly as P, fmpq as F, fmpz_poly, nmod_poly, ctx, arb, arb_poly
from real_roots import roots

assert __debug__
sys.set_int_max_str_digits(0)
base=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(base/'erk11-quadratic-consecutive-regular-closure'))
from crt import resultant, verify_evaluations

def model():
    m=runpy.run_path(str(base/'erk11-quadratic-s-eight-u-nine-mixed'/'replay.py'))
    (G,Hn,C0),Qcontact=m['build'](False)
    C39=next(q for q,e in C0.factor()[1] if q.degrees()==(39,38))
    assert G.degrees()==(34,36) and Hn.degrees()==(82,84)
    PC=m['PC']
    C=fmpq_mpoly_ctx.get(('r','y','X'))
    r,y,X=C.gens()
    Y=1-X;A=6*r*r-16*r+12;E=A-6*y*y;N=2*A+6*y*(2*r-3)
    Q=12*(2*r-3+2*y)*Y**2+3*E*Y-N*y
    R=E*(X-1)+N*y
    K=Y*(Y-y);H=X*(X-r)
    W=-K*R*(2*Y-y)
    def primitive(p):
        return C.from_dict({(i,j,k+1):c/(k+1) for (i,j,k),c in p.to_dict().items()})
    def integral(p,d=0):
        co={}
        for (i,j,k),a in p.to_dict().items():
            co[i,j,0]=co.get((i,j,0),0)+a/(k+d+1)
        return C.from_dict(co)
    def reduce(p):
        assert p.degrees()[2]==0
        return PC.from_dict({(i,j):v for (i,j,k),v in p.to_dict().items()})
    J=integral(W)-primitive(W);I=primitive(Q*H)
    mp=Q*K*R*H
    m0,m1,m2,m3=[reduce(integral(mp,j)) for j in range(4)]
    D=m0*m2-m1*m1;S=m0*m3-m1*m2;T=m1*m3-m2*m2
    a0,a1=[reduce(integral(J*Q*H,j)) for j in range(2)]
    q0,q1=[reduce(integral(Q*mp,j)) for j in range(2)]
    mu,M=reduce(integral(I*Q*K*R)),reduce(integral(J*I))
    g0,g1=q1*M-mu*a1,mu*a0-q0*M
    assert g0.degrees()==g1.degrees()==(12,13)
    raw=D*g0*g0+S*g0*g1+T*g1*g1
    # The norm's reduction by live denominator factors only; independently
    # match the inherited primitive numerator up to a rational scale.
    assert raw%G==0
    d=raw//G
    # In these cleared scales the ordinary D is the only possible canceled
    # nonconstant divisor; record explicitly which quotient FLINT obtained.
    assert d.is_constant() or (d%D==0 and (d//D).is_constant())
    F0=D*a1*a1-S*a1*a0+T*a0*a0
    guards={89:(D,a0*T-a1*S),240:(F0,Qcontact)}
    return (G,Hn,C39,g0,g1),guards,m['axis'],m['spec']

def monic(p):return p/p[p.degree()]
def fast(p):return roots(p.numer())
def prep(p):
    d=p.to_dict();a=[[] for _ in range(p.degrees()[0]+1)]
    for (i,j),v in d.items():a[i].append((j,v))
    return a,p.degrees()[1]
def at_y(z,y):
    a,n=z;yp=[y**j for j in range(n+1)]
    return arb_poly([sum(v*yp[j] for j,v in row) for row in a])
def integral(p,shift=0):return sum(a/(i+1+shift) for i,a in enumerate(p.coeffs()))
def prim(p):return arb_poly([0]+[a/(i+1) for i,a in enumerate(p.coeffs())])
def origin_kernel(x):
    a,c=arb(1),2*x-1
    ans=1-3*c
    for j in range(1,5):
        a,c=c,((2*j+1)*(2*x-1)*c-j*a)/(j+1)
        ans+=((-1)**(j+1))*(2*j+3)*c
    return ans

def width(r,y,g0,g1):
    e=6*r*r-16*r+12;E=e-6*y*y;N=2*e+6*y*(2*r-3)
    assert not (E.contains(0) or g1.contains(0))
    t=N/E;v,th=1-t*y,1-y
    assert all(not a.contains(0) for a in (t,t-1,t-2,4*t-3))
    X=arb_poly([0,1]);Y=1-X
    Q=12*(2*r-3+2*y)*(Y*Y)+3*E*Y-N*y
    M=Q*X*(X-r)*Y*(Y-y)*(X-v)
    w=[integral(M,j) for j in range(4)]
    D,S=w[0]*w[2]-w[1]**2,w[0]*w[3]-w[1]*w[2]
    assert not D.contains(0)
    s=-g0/g1;u=S/D-s
    seven=list(map(arb,(0,r,s,u,v,th,1)))
    assert all(not (a-b).contains(0) for a,b in combinations(seven,2))
    return Q,seven,t

def strict_main(Q,z,t):
    zero,r,s,u,v,th,one=z
    assert all(not Q(x).contains(0) for x in z)
    X=arb_poly([0,1]);hull=Q
    for x in z:hull=hull*(X-x)
    assert hull.degree()==9
    Hprime=hull.derivative()
    L=arb_poly([sum(hull[k]/(k-j) for k in range(j+1,10)) for j in range(9)])
    q0,q1,q2=Q.coeffs()
    disc=q1*q1-4*q0*q2
    assert disc>0 and not q2.contains(0)
    dv=disc.sqrt()
    all_n=z+[(-q1+sign*dv)/(2*q2) for sign in (-1,1)]
    d=[Hprime(x) for x in all_n];l=[L(x) for x in all_n]
    assert all(not x.contains(0) for x in d+l)
    b=[a/z for a,z in zip(l,d)]
    assert all(not x.contains(0) for x in b)
    nneg=sum(bool(x<0) for x in b)
    if nneg not in (1,2):return ('inertia',nneg)
    fr=-prim(X*X*Q)(r);fs=(r*prim(X*Q)-prim(X*X*Q))(s)
    L0,Lr,Ls=l[0],l[1],l[2]
    U0=d[0]-36*L0
    c=t**3*(6*t**2-15*t+10)
    v0=L(th)*(1-v)*(v-th)
    v1=(1-th)*L(v)*c-L(th)*(1-v)
    def rg(x):return (1-x)*(v0+v1*(x-th))
    rg0,rgr,rgs=rg(0),rg(r),rg(s)
    ratio=fr*Lr*(U0*rgs+rg0*Ls*origin_kernel(s))-fs*Ls*(U0*rgr+rg0*Lr*origin_kernel(r))
    assert not ratio.contains(0)
    return ('ratio','+' if ratio>0 else '-')

def inventory(Rr,Ry):
    x=P([0,1]);l=x-F(3,4);h=x-F(3,2);q=x*x-F(8,3)*x+2
    rlow=(x-1)**2*h**6*q**96*l**210
    ylow=(x-1)**2*x**204*l**210
    out=[]
    for R,low,want in ((Rr,rlow,[(6,2),(89,2),(135,2),(240,1),(950,1)]),
                        (Ry,ylow,[(89,2),(135,2),(240,1),(950,1)])):
        assert R%low==0
        parts=(R//low).factor()[1]
        assert sorted((p.degree(),e) for p,e in parts)==want
        out.append({p.degree():monic(p) for p,e in parts})
    return out

def real_match(model,parts):
    G,H,C,g0,g1=model
    rp,yp=parts
    rr={k:fast(p) for k,p in rp.items()}
    yy={k:fast(p) for k,p in yp.items()}; yy[1]=[arb(F(3,4))]
    assert {k:len(v) for k,v in rr.items()}=={6:2,89:17,135:11,240:16,950:94}
    assert {k:len(v) for k,v in yy.items()}=={1:1,89:17,135:11,240:16,950:94}
    for a in (rr,yy):
        allr=sum(a.values(),[])
        assert all(not x.overlaps(y) for x,y in combinations(allr,2))
    work=list(map(prep,(G,C,H,g0,g1)))
    left=Counter();counts=Counter();match={89:{},240:{}};total=0
    for j,Y in yy.items():
        for l,y in enumerate(Y):
            e=[at_y(p,y) for p in work[:2]];f=None
            for i,R in rr.items():
                for k,r in enumerate(R):
                    total+=1
                    if any(not a(r).contains(0) for a in e):continue
                    left[i,j]+=1
                    assert i==j and i in (89,135,240,950)
                    if f is None:f=[at_y(p,y) for p in work[2:]]
                    if i==135:
                        n=f[0](r)
                        assert not n.contains(0)
                        print(f'Physical degree-135 boxes ({k},{l}): second norm is '+('+' if n>0 else '-'))
                    elif i in match:
                        assert k not in match[i]
                        match[i][k]=l
                        if i==240:
                            Q,z,t=width(r,y,f[1](r),f[2](r))
                            assert not Q(z[2]).contains(0)  # ordered s is not the contact
                    else:
                        gate,verdict=strict_main(*width(r,y,f[1](r),f[2](r)))
                        counts[gate]+=1
                        print(f'Physical degree-950 boxes ({k},{l}): {gate} {verdict}.')
    assert total==19460 and sum(left.values())==138
    assert dict(left)=={(89,89):17,(135,135):11,(240,240):16,(950,950):94}
    assert dict(counts)=={'ratio':61,'inertia':33}
    print('19,322 width pairs fail first norm or cross; 11 fail second norm, 61 fail mixed determinant, 33 fail inertia.')
    return rr,yy,match

def finite_guards(parts,gs,axis,spec,rr,yy,match):
    specs={89:(238,37,21,(10,16),[32,1],[(1,2),(1,24),(1,24),(89,1),(99,1)],31),
           240:(768,23,22,(22,24),[17,1],[(1,2),(1,76),(1,80),(89,2),(192,1),(240,1)],60)}
    for d,(A,B) in gs.items():
        p,q=parts[0][d],parts[1][d]
        rd,prime,x,ds,gm,yparts,ny=specs[d]
        rproj,yproj=[axis(A.resultant(B,1-j),j) for j in (0,1)]
        assert rproj.degree()==yproj.degree()==rd
        assert not (rproj%p or yproj%q)
        for C in (A,B):
            lead=P([C.to_dict().get((i,C.degrees()[1]),0) for i in range(C.degrees()[0]+1)])
            assert p.gcd(lead)==1
            assert all(int(v.denominator)%prime for v in C.to_dict().values())
        # If the characteristic-zero Sylvester rank were <m+n-1, every
        # corresponding minor would be divisible by the primitive r factor.
        # This is impossible at the exact good-residue evaluation below.
        assert int(p.numer()[d])%prime and not nmod_poly(list(p.numer()),prime)(x)
        def red(U):
            return nmod_poly([int(a.numerator)*pow(int(a.denominator),-1,prime)%prime for a in U],prime)
        a,b=[red(spec(C,F(x))) for C in (A,B)]
        assert (a.degree(),b.degree())==ds
        assert list(a.gcd(b))==gm
        yp=yproj.factor()[1]
        assert sorted((p.degree(),e) for p,e in yp)==yparts
        yall=[];phys=[]
        for h,e in yp:
            is_q=monic(h)==q
            z=yy[d] if is_q else fast(h)
            if is_q:phys.extend(range(len(yall),len(yall)+len(z)))
            yall+=z
        assert len(yall)==ny
        assert len(phys)==len(rr[d])==len(match[d])
        assert all(not a.overlaps(b) for a,b in combinations(yall,2))
        pre=list(map(prep,(A,B)))
        ev=[tuple(at_y(p,y) for p in pre) for y in yall]
        for k,r in enumerate(rr[d]):
            actual=[j for j,ab in enumerate(ev) if all(c(r).contains(0) for c in ab)]
            assert actual==[phys[match[d][k]]]
            print(f'Degree-{d} r box {k}: unique exact finite guard in opposite-axis box {actual[0]}.')
    print('All 33 remaining real pairs are exact forbidden guards (17 D=0; 16 ordered Q(u)=0).')

def main():
    cfg=argparse.ArgumentParser()
    cfg.add_argument('--workers',type=int,default=3)
    j=cfg.add_mutually_exclusive_group()
    j.add_argument('--write-axes',type=Path)
    j.add_argument('--verify-axes',type=Path)
    s=cfg.parse_args()
    ts=monotonic()
    ctx.prec=768
    m,guards,axis,spec=model(); G,H,C=m[:3]
    x=P([0,1]);l=x-F(3,4)
    for r,w in ((F(3,4),l**14),(F(3,2),P([1]))):
        assert spec(G,r).gcd(spec(C,r))==w
    print('Boundary fibers r=3/4 and r=3/2 are (y-3/4)^14 and 1.',flush=True)
    if s.write_axes:s.write_axes.mkdir(parents=True,exist_ok=True)
    R=[]
    for j,a in enumerate(('r','y')):
        nm=f'u9-full-{a}.poly'
        if s.verify_axes:
            r=P([int(b) for b in (s.verify_axes/nm).read_text().splitlines()])
            verify_evaluations(G,C,j,r,s.workers)
        else:
            r=resultant(G,C,j,s.workers)
            if s.write_axes:(s.write_axes/nm).write_text('\n'.join(str(b) for b in r)+'\n')
        R.append(r)
    assert [z.degree() for z in R]==[2060,2054]
    a=inventory(*R)
    rr,yy,match=real_match(m,a)
    finite_guards(a,guards,axis,spec,rr,yy,match)
    print(f'Complete elapsed {monotonic()-ts:.1f} s; peak parent/child process RSS '
          f'{resource.getrusage(resource.RUSAGE_SELF).ru_maxrss}/'
          f'{resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss} KiB.')

if __name__=='__main__':main()
