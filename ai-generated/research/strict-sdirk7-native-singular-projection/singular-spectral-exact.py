#!/usr/bin/env python3
"""Exact small v-cofactor certificate; all formal z coefficients use Q[u]/kappa."""
from argparse import ArgumentParser
from importlib.util import spec_from_file_location, module_from_spec
from pathlib import Path
from time import monotonic
from math import lcm
import sys,json
from flint import fmpq_poly as FP, fmpq

p=ArgumentParser(description=__doc__)
p.add_argument('research',type=Path)
p.add_argument('--write',type=Path)
p.add_argument('--read',type=Path)
args=p.parse_args()
R=args.research.resolve()
loc=R/'strict-sdirk7-eight-real-singular-ghosts'/'check-singular.py'
spec=spec_from_file_location('sg',loc); j=module_from_spec(spec);sys.modules[spec.name]=j;spec.loader.exec_module(j)
s=j.s;z,u,v=j.z,j.u,j.v
O=FP(); I=FP([1]); ZZ=FP([0,1])
X=(ZZ,O); zero=(O,O); one=(I,O)

def add(a,b):return a[0]+b[0],a[1]+b[1]
def neg(a):return -a[0],-a[1]
def sub(a,b):return add(a,neg(b))
def mul(a,b):
    c=a[1]*b[1]; x=a[0]*b[0]+c
    return x,(a[0]+a[1])*(b[0]+b[1])-x+c+c
def pw(a,n):
    c=one
    while n:
        if n&1:c=mul(a,c)
        n>>=1
        if n:a=mul(a,a)
    return c

def dv(a,b):
    c,d=b
    den=c*c+2*c*d-d*d
    assert den
    x,y=mul(a,(c+2*d,-d))
    x,r=divmod(x,den);y,t=divmod(y,den)
    assert not r and not t,("non-exact",x.degree(),y.degree(),r.degree(),t.degree())
    return x,y

def trim(a):
    while a and a[-1]==zero:a.pop()
    return a
def plus(a,b):
    n=max(len(a),len(b))
    return trim([add(a[i] if i<len(a) else zero,b[i] if i<len(b) else zero) for i in range(n)])
def scale(a,b):return trim([mul(k,b) for k in a])
def conv(a,b):
    if not a or not b:return []
    r=[zero]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x==zero:continue
        for j,y in enumerate(b):
            if y!=zero:r[i+j]=add(r[i+j],mul(x,y))
    return trim(r)
def pren(a,b,n,m):
    """Return fixed pseudo-remainder, power and Q-cofactor."""
    c=[]; d=b[m]
    for k in range(n,m-1,-1):
        w=neg(a[k] if len(a)>k else zero)
        c=plus(scale(c,d),[zero]*(k-m)+[w])
        a=plus(scale(a,d),[zero]*(k-m)+scale(b,w))
    return a,pw(d,n-m+1),c

def fromsp(poly):
    """Ascending v coefficients, each Q[z]^2 reduced by u²=2u+1."""
    f=s.Poly(poly,v,u,z,domain=s.QQ)
    C=[[[] for _ in range(2)] for _ in range(int(f.degree(v))+1)]
    upow=[(1,0),(0,1)]
    for _ in range(2,int(f.degree(u))+1):a,b=upow[-1];upow.append((b,a+2*b))
    for (h,i,k),a in f.terms():
        for w,t in enumerate(upow[i]):
            if not t:continue
            q=C[h][w]
            q.extend([0]*max(0,k+1-len(q)))
            q[k]+=fmpq(int(a.p)*t,int(a.q))
    return trim([tuple(FP(y) for y in b) for b in C])

def fromzpol(f):
    return fromsp(f)[0]
def fz(f):
    p,q=f
    def to_expr(x):
        return sum(s.Rational(int(a.numerator),int(a.denominator))*z**i for i,a in enumerate(x.coeffs()) if a)
    return to_expr(p)+u*to_expr(q)
def columns(f):
    a,b=f
    return [tuple(t[k] for t in f) for k in range(max(len(a),len(b)))]
def mk(cols):
    return tuple(FP([a[i] for a in cols]) for i in range(2))
def lc(f):
    c=columns(f)[-1]
    return FP([c[0]]),FP([c[1]])
def ct(n):
    return FP([n]),O
def coeff_dump(fs):
    den=lcm(*(int(a.denominator) for f in fs for col in columns(f) for a in col))
    vals=[[[int(a*den) for a in col] for col in columns(f)] for f in fs]
    return den, vals

def raw(front):
    H,B=j.profile(front,u),j.profile('A',v)
    F,G=j.adv(H),j.adv(B)
    T,L,M=j.cross(H,G),j.cross(H,G,1),j.cross(F,B,1)
    S0,S1,S2=[j.cross(H,B,i) for i in range(3)]
    Q=5040*36*4*j.cross(F,G)
    P=5040**3*36*4**3*s.expand(S2*T*T-(L+M)*S1*T+L*M*S0)
    return fromsp(Q),fromsp(P)

def produce(front):
    t=monotonic()
    q,p=raw(front);assert len(q)==4 and len(p)==10
    A,ap,aq=pren(p,q,9,3);assert len(A)==3
    B,bq,ba=pren(q,A,3,2);assert len(B)==2
    b0,b1=B; a0,a1,a2=A
    h=[sub(mul(b1,a1),mul(b0,a2)),mul(b1,a2)]
    w=plus([mul(b1,b1)],scale(conv(h,ba),ct(-1)))
    wp=scale(w,ap)
    wq=plus(conv(w,aq),scale(h,neg(bq)))
    denominator=mul(pw(a2,2),pw(q[-1],14))
    print(front,'extended pseudo cofactor; before division',[(len(w), max(max(i.degree() for i in a) for a in w)) for w in (wq,wp)],flush=True)
    assert len(wq)<=9 and len(wp)<=3
    wp=[dv(f,denominator) for f in wp];wq=[dv(f,denominator) for f in wq]
    res=dv(add(sub(mul(a2,pw(b0,2)),mul(mul(b0,b1),a1)),mul(pw(b1,2),a0)),denominator)
    assert plus(conv(wp,p),conv(wq,q))==[res]
    print(front,'raw Res degree',len(columns(res))-1,'Q cofactor bounds',len(wq)-1,max(len(columns(a)) for a in wq)-1,
          'P cofactor bounds',len(wp)-1,max(len(columns(a)) for a in wp)-1,'pseudo rec',round(monotonic()-t,2),flush=True)
    facs=sorted(j.exact_project(front),key=lambda a:a[1])
    fz0 = [f for d,e,f,_,_ in facs if d==4 and e==3][0]
    ordered=[fromzpol(f) for d,e,f,_,_ in facs if d==4]
    F=[fromzpol(f) for d,e,f,_,_ in facs if d==30][0]
    den=[coeff_dump([a])[0] for a in (F,*ordered)]
    integral=[mul(ct(n),f) for n,f in zip(den,(F,*ordered))]
    struct=one
    for e,g in enumerate(integral[1:],1):struct=mul(struct,pw(g,e))
    pure=0
    cols=columns(res)
    while cols[pure]==(0,0):pure+=1
    model=mul(pw(X,pure),mul(integral[0],struct))
    # Use the *exact* scalar from both leading vectors, not the modular value.
    N=dv(lc(res),lc(model))
    assert res==mul(N,model) and N!=zero
    nz,Wx=coeff_dump([N])
    nw,y=coeff_dump(wq+wp)
    # Leading resultant scalar may depend on u; earn it by exact multiplication by its conjugate.
    con=(N[0]+2*N[1],-N[1]);ns=mul(N,con)
    assert ns[1]==0 and len(ns[0])==1 and ns[0][0]!=0
    # Absorb con and all denominator factors into cofactors => integer * model.
    n,weights=coeff_dump([mul(a,con) for a in wq+wp])
    n=lcm(n,int(ns[0][0].denominator))
    weights=[[[int(a*n) for a in col] for col in columns(mul(f,con))] for f in wq+wp]
    norm=int(ns[0][0]*n)
    assert plus(conv([mk(a) for a in weights[:len(wq)]],q),conv([mk(a) for a in weights[len(wq):]],p))==[mul(ct(norm),model)]
    print(front,'z shift',pure,'factor denom digits',[len(str(a)) for a in den],
          'leading columns',[columns(lc(a)) for a in integral],
          'norm digits',len(str(norm)),'record digits',max(len(str(abs(i))) for w in weights for col in w for i in col),
          'total sec',round(monotonic()-t,2),flush=True)
    out=dict(front=front,shift=pure,norm=norm,z30=coeff_dump(integral[:1])[1][0],
             quartics=coeff_dump(integral[1:])[1],qWeights=weights[:len(wq)],pWeights=weights[len(wq):])
    out['quarticReads']=make_quartic_reads(B,integral[1:])
    return out

def make_quartic_reads(B, fs):
    sqrt2=j.K.convert(s.sqrt(2))
    def scalar(c):return j.K.convert(s.Rational(int(c.numerator),int(c.denominator)))
    def qpoly(a):
        return s.Poly.from_dict({(i,):scalar(c+d)+scalar(d)*sqrt2
                                for i,(c,d) in enumerate(columns(a))},z,domain=j.K)
    def back(g):
        parts=[]
        for k in range(g.degree()+1) if g else ():
            c=j.K.to_sympy(g.rep.to_dict().get((k,),j.K.zero))
            col=s.Poly(c.subs(s.sqrt(2),u-1),u,domain=s.QQ)
            parts.append(tuple(fmpq(int(col.nth(i).p),int(col.nth(i).q)) for i in range(2)))
        return mk(parts)
    b0,b1=B
    assert all(not any(x[k] for x in B[i]) for i in range(2) for k in range(14))
    c=[(FP(t[0].coeffs()[14:]),FP(t[1].coeffs()[14:])) for t in B]
    records=[]
    for i,f in enumerate(fs):
        # The linear read here is unshifted; v=0,1,2 must not be assumed.
        k=2-i
        F=qpoly(f); C1=qpoly(c[1])
        Q,rr=(qpoly(add(c[0],mul(ct(k),c[1])))).div(F)
        assert not rr
        h,k1,g=F.gcdex(C1.rem(F))
        assert g==1
        wa,wb=back(h),back(k1)
        # Use the small quartic-reduced B1 in the inverse calculation; the
        # coefficient equality converts it back to the original B1.
        cfb,crem=C1.div(F)
        assert C1==crem+cfb*F
        d1,[qc]=coeff_dump([back(Q)])
        d2,[wf,wb]=coeff_dump([back(h-k1*cfb),wb])
        records.append(dict(stride=2-i,readScale=d1,readQuot=qc,unitNorm=d2,
                            unitFactorWeight=wf,unitLeadWeight=wb))
        assert add(mul(mk(wf),f),mul(mk(wb),c[1]))==ct(d2)
        assert mul(ct(d1),add(c[0],mul(ct(2-i),c[1])))==mul(f,mk(qc))
        print('quartic rear stride',2-i,'readScale',d1,'unit norm digits',len(str(d2)),flush=True)
    assert all(mul(pw(X,14),d)==e for d,e in zip(c,B))
    return records,coeff_dump(c)[1]

def verify(data):
    for t in data:
        q,p=raw(t['front'])
        n=t['norm']; assert n!=0
        f,*g=[mk(a) for a in [t['z30']]+t['quartics']]
        assert len(columns(f))==31 and all(len(columns(a))==5 for a in g)
        wq,wp=[[mk(a) for a in t[k]] for k in ('qWeights','pWeights')]
        target=mul(ct(n),mul(pw(X,t['shift']),mul(f,mul(mul(g[0],pw(g[1],2)),pw(g[2],3)))))
        assert plus(conv(q,wq),conv(p,wp))==[target]
        A,_,_=pren(p,q,9,3); B,_,_=pren(q,A,3,2)
        rows,cols=t['quarticReads']
        a,b=map(mk,cols)
        ZZ14=pw(X,14)
        assert B==[mul(ZZ14,a),mul(ZZ14,b)]
        for ff,d in zip(g,rows):
            assert d['readScale']>0 and d['unitNorm']>0
            assert mul(ct(d['readScale']),add(a,mul(ct(d['stride']),b)))==mul(ff,mk(d['readQuot']))
            assert add(mul(mk(d['unitFactorWeight']),ff),mul(mk(d['unitLeadWeight']),b))==ct(d['unitNorm'])

if args.read:
    data=json.loads(args.read.read_text())
else:
    data=[produce(a) for a in 'ZA']
verify(data)
if args.write:args.write.write_text(json.dumps(data,separators=(',',':'))+'\n')
