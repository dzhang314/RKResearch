#!/usr/bin/env python3
"""Regular endpoint/trace arithmetic chart when physical fourth repeats the front D."""
from itertools import combinations
from flint import fmpq as Q, fmpq_poly, fmpq_mpoly_ctx
from sympy import QQ, Poly, symbols
from sympy.polys.rings import ring

C=fmpq_mpoly_ctx.get(("h","u","v"),ordering="lex")
h,u,v=C.gens()
m=1+h
cm=Q(6,7)*m*m
cc=Q(3,35)*m**4
def L4(x):return x**4-cm*x*x+cc
L=L4(h)
A=h*h-Q(3,5)*m*m
Rn=(cm-h*h)*A+L
def n(t):return t*(A*t*t-Rn)
def exquo(p,q):
    a,b=divmod(p,q)
    assert not b
    return a
def strip(f,gs):
    assert f
    for g in gs:
        while not f.is_constant():
            q=f.gcd(g)
            if q.is_constant():break
            f=exquo(f,q)
    return f/f.leading_coefficient()
def deg(p):return tuple(map(int,p.degrees()))
def coeff3(poly):return {(int(i),int(j),int(k)):c for (i,j,k),c in poly.to_dict().items()}
def hpoly(poly):
    d=coeff3(poly)
    assert all(j==k==0 for i,j,k in d)
    return fmpq_poly([d.get((i,0,0),0) for i in range(int(poly.degrees()[0])+1)] if d else [])
def phase(w):
    x,y=w-h,2*w-h
    k=1+2*w-w*w
    d=-2+w+4*w*w-w**3
    c=4*w**3-12*w*w+3*w+2
    nx,ny=n(x),n(y)
    ap=exquo(-y*c*nx-x*d*ny,w)
    bp=exquo(c*nx+d*ny,w)
    gd=(w,3*w-2,k,c,d,nx,ny,x+h,x-h,y+h,y-h,ap,bp,ap*ap*A-bp*bp*Rn)
    return x,y,k,d,c,ap,bp,gd
x,y,k,d,c,au,bu,gu=phase(u)
X,Y,k1,d1,c1,av,bv,gv=phase(v)
Fu=au*bv+av*bu
Du,Dv=k*c,k1*c1
Zu=-bu*Dv
Zv=-bv*Du
Zs,Zd=Zu+Zv,Zu-Zv
PS=bu*bv
trC=-12*m**4*(10-Q(5,3)*m)+12*m*m*(10-Q(10,9)*m)*h*h
tr0=12*m*m*(10-Q(10,9)*m)*A-35*L*(6-m)
tr2=12*m**4*(10-Q(5,3)*m)*A-35*L*m*m*(6-Q(5,3)*m)
Dtr=tr2-h*h*tr0
E7=8*h**7-48*h**6-444*h**5+1100*h**4-150*h**3-2052*h*h-1263*h-219
assert 3*Dtr==E7
def scaled(t):
    f=t*t-h*h
    # 2h Dtr Du Dv Y evaluated at t, separated into T coefficients.
    y0=h*Dtr*L*Zs+Dtr*L*Zd*t+(-2*h*trC*PS-h*tr0*L*Zs)*f
    y1=-h*Dtr*Zs+Dtr*Zd*t+h*tr0*Zs*f
    return y0,y1
def row(t,r,d0,z,w):
    y0,y1=scaled(t)
    return (r*d0*y0-2*h*Dtr*L4(t)*d0*d0*w,
            r*d0*y1+2*h*Dtr*r*r*z)
rows=(row(x,k,C.constant(1),Zu,Zv),row(y,-k*c,d,Zu,Zv),
      row(-X,k1,C.constant(1),Zv,Zu))
base=(h,m,L,A,Dtr,u-v,*gu,*gv,x+X,x+Y,y+X,y+Y)
assert all(base)
# qaff(-h)-1: genuine division by 3D0 only.
assert u**3+5*u*u-u-2-3*d==(u-2)*(4*u*u+u-2)

def spec2(poly):
    out={}
    for (i,j,k),z in coeff3(poly).items():
        i0=(i,0,k)
        out[i0]=out.get(i0,Q(0))+z*2**j
    return C.from_dict({i:c for i,c in out.items() if c})
def specq(poly):
    d=coeff3(poly)
    powers=[(Q(1),Q(0))]
    for _ in range(max([j for i,j,k in d]+[0])):
        a,b=powers[-1]
        powers.append((b/2,a-b/4))
    out={}
    for (i,j,k),z in d.items():
        for j0,w in enumerate(powers[j]):
            ijk=(i,j0,k)
            out[ijk]=out.get(ijk,Q(0))+z*w
    return C.from_dict({ijk:z for ijk,z in out.items() if z})

for label,red,upoly in (("u=2",spec2,None),("4u²+u−2",specq,4*u*u+u-2)):
    gd=tuple(map(red,base))
    if any(not x for x in gd):
        print(label,"identically invalid true guard",flush=True)
        continue
    # All initial divisions are by true guards in Q[h,u,v].
    g0=red(strip(Fu,base))
    assert g0
    needs=[]
    for (i,(a0,a1)),(j,(b0,b1)) in combinations(enumerate(rows),2):
        f0=red(strip(a0*b1-a1*b0,base))
        if f0:
            needs.append((i,j,f0))
    uguard=[q for q in gd if q.degrees()[2]==0]
    hguard=[q for q in uguard if q.degrees()[1]==0]
    cand=None
    projections=[]
    for i,j,f0 in sorted(needs,key=lambda a:a[2].degrees()[2]):
        P=red(g0.resultant(f0,"v"))
        if not P:
            print(label,i,j,"v-resultant identically zero",flush=True)
            continue
        P=red(strip(P,uguard))
        assert P
        print(label,i,j,"v projection",deg(P),flush=True)
        projections.append(P)
        if upoly is not None:
            P=P.resultant(upoly,"u")
        if not P:
            print(label,i,j,"u-resultant identically zero",flush=True)
            continue
        P=hpoly(strip(P,hguard))
        cand=P if cand is None else cand.gcd(P)
        print(label,i,j,"h projection",P.degree(),"common",cand.degree(),flush=True)
        if cand.degree()==0:
            break
    assert cand is not None
    print(label,"h factors",[(q.degree(),e) for q,e in cand.factor()[1]],flush=True)
    for hp,_ in cand.factor()[1]:
        hs=symbols("h")
        K=QQ.alg_field_from_poly(Poly(sum(hs**i*QQ.to_sympy(QQ.convert(hp[i]))
                        for i in range(len(hp))),hs,domain=QQ))
        UR,ui=ring("ui",K)
        eta=K.unit
        def spl(poly):
            out={}
            for (i,j,k),z0 in coeff3(poly).items():
                jk=(j,k)
                out[jk]=out.get(jk,K.zero)+K.convert(QQ.convert(z0))*eta**i
            return {k:z for k,z in out.items() if z}
        def on_u(poly):
            d0=spl(poly)
            assert all(k==0 for j,k in d0)
            return UR.from_dict({(j,):z for (j,k),z in d0.items()})
        us=ui-2 if upoly is None else 4*ui*ui+ui-2
        for P in projections:
            us=us.gcd(on_u(P))
        pre=us.degree()
        killed_u=[]
        for gi,gt in enumerate(uguard):
            while us.degree()>0:
                f0=us.gcd(on_u(gt))
                if f0.degree()==0:
                    break
                killed_u.append((gi,f0.degree()))
                us=us.exquo(f0)
        print(label,"h fibre",hp.degree(),"u raw / guarded",pre,us.degree(),killed_u,flush=True)
        for mu,_ in us.factor_list()[1]:
            def trim(l):
                while l and not l[-1]:
                    l.pop()
                return l
            def iv(z):
                a,b,c=z.gcdex(mu)
                assert c.degree()==0
                return a.quo_ground(c.LC).rem(mu)
            def on_v(poly):
                b0=spl(poly)
                pp=[UR.zero]*(max([k for j,k in b0]+[0])+1)
                for (j,k),a0 in b0.items():
                    pp[k]+=a0*ui**j
                return trim([p.rem(mu) for p in pp])
            def dm(f,g):
                f=f.copy()
                q=[UR.zero]*max(0,len(f)-len(g)+1)
                x=iv(g[-1])
                while len(f)>=len(g):
                    k=len(f)-len(g)
                    l=(f[-1]*x).rem(mu)
                    q[k]=l
                    for j,w in enumerate(g):
                        f[k+j]=(f[k+j]-l*w).rem(mu)
                    trim(f)
                return trim(q),f
            def gcd(f,g):
                while g:
                    f,g=g,dm(f,g)[1]
                if f:
                    x=iv(f[-1])
                    f=[(y*x).rem(mu) for y in f]
                return f
            vs=on_v(g0)
            for _,_,f0 in needs:
                vs=gcd(vs,on_v(f0))
            assert vs,("all specialized v rows vanish",label,hp,mu)
            raw=len(vs)-1
            removed=[]
            for ii,G in enumerate(gd):
                while len(vs)>1:
                    gt=gcd(vs,on_v(G))
                    if len(gt)==1:
                        break
                    removed.append((ii,len(gt)-1))
                    vs,rr=dm(vs,gt)
                    assert not rr
            print("exact v fibre",mu.degree(),raw,len(vs)-1,removed,flush=True)
            assert len(vs)==1,("actual exceptional v root remains",label,hp,mu)
