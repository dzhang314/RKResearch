#!/usr/bin/env python3
"""Directed rational chronological proofs before the fourth actual weighted raw."""
from ast import Assign, FunctionDef, Module, Name, parse
from hashlib import sha256
from itertools import combinations, permutations
from math import prod
from os import environ, pathsep
from pathlib import Path
from sys import argv
from types import ModuleType

assert argv[1:] in ([],['direct'])
direct=bool(argv[1:])
here=Path(__file__).resolve().parent
roots0=tuple(Path(r).resolve() for r in environ.get('RK_M5_INPUT_ROOTS',str(here.parent)).split(pathsep))
pins=dict(line.split('\t') for line in (here/'PINNED.tsv').read_text().splitlines()[1:])
parent=next((n,h) for n,h in pins.items() if n.endswith('-raw15-fifth-closure'))
source=next(r/parent[0]/'gate.py' for r in roots0 if (r/parent[0]/'SHA256SUMS').is_file() and
            sha256((r/parent[0]/'SHA256SUMS').read_bytes()).hexdigest()==parent[1])
tree=parse(source.read_text(),filename=str(source))
def target(s,n):
    return isinstance(s,Assign) and any(isinstance(t,Name) and t.id==n for t in s.targets)
idx=next(i for i,n in enumerate(tree.body) if target(n,'tot_f'))
O=ModuleType('early_arb')
O.__file__=str(source)
exec(compile(Module(body=tree.body[:idx],type_ignores=tree.type_ignores),str(source),"exec"),O.__dict__)
assert direct==O.direct
B=O.Box.get
M=O.M
at,add,mul,sc,mm,interp,tap=(getattr(O,n) for n in ('at','add','mul','sc','mm','interp','tap'))
first=next(n for n in tree.body if isinstance(n,FunctionDef) and n.name=='calc')
i0=next(i for i,n in enumerate(first.body) if isinstance(n,FunctionDef) and n.name=='scalar4')
raw=next(n for n in first.body if target(n,'rows_abc'))
first.name='open_three'
first.body=first.body[:i0]+[raw]+parse('return Cubes,L4,L5,K2,rows_abc').body
exec(compile(Module(body=[first],type_ignores=[]),str(source),"exec"),O.__dict__)
clocks=O.roots+(B(1),)
augmented=((52147989,), (353952469,), (101120833,), (93631062,), (97125627,), (37550188,),
 (116467310,), (94294312,), (97167531,), (53431479,), (71496896,),
 (89248536,97408623,101478567), (70851911,),
 (77873505,92728621,96916982), (85814486,92689965,97203921))

def syl(f,g,m,n):
    # Both inputs are ascending and padded, including any actual leading drop.
    assert len(f)<=m+1 and len(g)<=n+1
    f=(0,)*(m+1-len(f))+tuple(reversed(f))
    g=(0,)*(n+1-len(g))+tuple(reversed(g))
    A=tuple((0,)*i+f+(0,)*(n-i-1) for i in range(n))+tuple(
            (0,)*i+g+(0,)*(m-i-1) for i in range(m))
    k=m+n
    if direct:
        out=B(0)
        for sig in permutations(range(k)):
            v=tuple(row[j] for row,j in zip(A,sig))
            if any(t==0 for t in v):continue
            out+=(-1)**sum(sig[i]>sig[j] for i,j in combinations(range(k),2))*prod(v)
        return out
    val=[B(1)]+[None]*((1<<k)-1)
    for mask in range(1,1<<k):
        i=mask.bit_count()-1
        js=tuple(j for j in range(k) if mask>>j&1)
        val[mask]=sum((-1)**(i-pos)*A[i][j]*val[mask^(1<<j)]
                      for pos,j in enumerate(js) if A[i][j]!=0)
    return val[-1]

def disc(cs):
    d,c,b,a=cs
    if direct:return -syl(cs,(c,2*b,3*a),3,2)/a
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

def polyI(p):
    return [B(0)]+[B(v)/(i+1) for i,v in enumerate(p)]
def hull(T):
    return mm(*((-v,1) for v in T))
def sym(T,k):
    return sum(prod(C) for C in combinations(T,k))
def wg(nodes,v,k):
    return sum(t**k*a for t,a in zip(nodes,v))
def normgl(T,L4,L5,x):
    return tuple(row[0] for row in tap(T, ([0],[1],[L4(x)],[L5(x)])[:len(T)]))
def fourth(T,Ds,L4,L5,r,z,K2,w=None,Q6=None):
    W=T+(r,)
    C=(r*r/2,r**3/3,r**4/4,r**5/5)
    R=(0,1,L4(r),L5(r))
    factor=lambda t:(t-z) if w is None else (t-z)*(t-w)
    signed=K2(r) if w is None else Q6(r)
    if direct:
        def read(d):
            row=tap(W,tuple([v+d*u] for v,u in zip(C,R)))
            return sum(t[0]*dt*factor(x) for t,dt,x in zip(row,Ds+(d,),W))-d*signed
        v0,v1,vm=(read(v) for v in (0,1,-1))
        return (v0,(v1-vm)/2,(v1+vm)/2-v0)
    outputs=tap(W,tuple(zip(C,R)))
    F=(sum(t[0]*d*factor(x) for t,d,x in zip(outputs,Ds,T)),
       sum(t[1]*d*factor(x) for t,d,x in zip(outputs,Ds,T))+outputs[-1][0]*factor(r)-signed,
       outputs[-1][1]*factor(r))
    return F

def two_early(T,Ds,rows,L4,L5,z,r,proper):
    J=add(add(interp(T,tuple(L5(t) for t in T)),sc(interp(T[:2],tuple(L4(t) for t in T[:2])),-sum(T))),[sym(T,2)])
    assert len(J)==3 and J[-1].sign()
    w=-J[1]/J[2]-z       # Exact Vieta, not a second prescribed finite field root.
    assert (w-z).sign() and all((w-t).sign() for t in T)
    T2=tuple(T[i] for i in proper)
    P=T2+(z,w)
    k6,l6=[],[]
    for i in proper:
        x=T[i]
        dt=Ds[i]
        W=rows[i]
        l6.append((wg(T,W,5)-x**6/6)/dt)
        k6.append(sum((t-z)*(t-w)*d*g for t,d,g in zip(T,Ds,W))/dt)
    for x in (z,w):
        g=normgl(T,L4,L5,x)
        l6.append(sum(T)*L5(x)-sym(T,2)*L4(x)+sym(T,3))
        k6.append(sum((t-z)*(t-w)*d*a for t,d,a in zip(T,Ds,g)))
    cL,cK=interp(P,l6),interp(P,k6)
    Q6=lambda t:at(cK,t)
    W=T+(r,)
    primitive=polyI(hull((B(0),)+W))
    q=(at(primitive,r),at(cL,r)-sym(W,1)*L5(r)+sym(W,2)*L4(r)-sym(W,3))
    f=fourth(T,Ds,L4,L5,r,z,None,w,Q6)
    sg=syl(q,f,1,2).sign()
    assert sg
    return sg

def after_four(T,Ds,rows,L4,L5,Kz,z,r,D,proper,s_choices):
    W=T+(r,)
    Ds=Ds+(D,)
    t0=tap(W,([r*r/2],[r**3/3+D],[r**4/4+L4(r)*D],[r**5/5+L5(r)*D]))
    rows=rows+([t[0] for t in t0],)
    pp=tuple(W[i] for i in proper)+(z,)
    ls,ks=[],[]
    for i in proper:
        t=W[i]; d=Ds[i]; y=rows[i]
        ls.append((wg(W,y,5)-t**6/6)/d)
        ks.append(sum(x*(x-z)*di*g for x,di,g in zip(W,Ds,y))/d)
    ls.append(sum(T)*L5(z)-sym(T,2)*L4(z)+sym(T,3))
    gs=normgl(T,L4,L5,z)
    ks.append(sum(t*(t-z)*dt*g for t,dt,g in zip(T,Ds,gs)))
    L6=interp(pp,ls)
    K3=interp(pp,ks)
    J=add(add(L6,sc(interp(T,tuple(L5(v) for v in T)),-sym(W,1))),
          add(sc(interp(T[:2],tuple(L4(v) for v in T[:2])),sym(W,2)),[-sym(W,3)]))
    if direct:
        def e(x):
            gt=normgl(W,L4,L5,x)
            return at(K3,x)-x*Kz(x)-sum(dt*(t-z)*(t-x)*g for dt,t,g in zip(Ds,W,gt))
        Z=tuple(B(v) for v in (0,1,-1,2))
        G=interp(Z,tuple(e(v) for v in Z))
    else:
        independent=tap(W,([0],[1],interp(T[:2],tuple(L4(t) for t in T[:2])),
                            interp(T,tuple(L5(t) for t in T))))
        G=add(K3,sc([0]+interp(T,tuple(Kz(t) for t in T)),-1))
        for t,dt,g in zip(W,Ds,independent):
            G=add(G,sc(mul(g,[t,-1]),-dt*(t-z)))
    assert len(J)==len(G)==4
    def divide(f):
        h=(f[1]+z*(f[2]+z*f[3]),f[2]+z*f[3],f[3])
        assert not (f[0]+z*h[0]).sign() # Exact division justified by the true equation.
        return h
    sg=syl(divide(J),divide(G),2,2).sign()
    assert sg
    q=[]
    for s in s_choices:
        nodes=W+(s,)
        C=(s**2/2,s**3/3,s**4/4,s**5/5,s**6/6)
        R=(0,1,L4(s),L5(s),at(L6,s))
        kk=(Kz(s),at(K3,s))
        if direct:
            def value(d):
                y=tuple(v[0] for v in tap(nodes,tuple([a+d*b] for a,b in zip(C,R))))
                return tuple(sum(dv*di*t**k*(t-z) for dv,di,t in zip(y,Ds+(d,),nodes))-d*kk[k]
                             for k in (0,1))
            c,u,v=(value(j) for j in (0,1,-1))
            fs=tuple((a,(b-c0)/2,(b+c0)/2-a) for a,b,c0 in zip(c,u,v))
        else:
            rr=tap(nodes, tuple(zip(C,R)))
            fs=[]
            for j in (0,1):
                factor=s**j*(s-z)
                fs.append((sum(g[0]*dt*t**j*(t-z) for t,dt,g in zip(W,Ds,rr)),
                           sum(g[1]*dt*t**j*(t-z) for t,dt,g in zip(W,Ds,rr))+rr[-1][0]*factor-kk[j],
                           rr[-1][1]*factor))
        u=syl(*fs,2,2).sign()
        assert u
        q.append(u)
    return sg,q

for a,b in permutations(clocks,2):
    assert a.sign()==b.sign()==1
    assert (a-b).sign() and (2*a-b).sign() and (2*b-a).sign()
for a,b,c in permutations(clocks,3):
    assert (b*b*c+a*b*b-4*a*b*c+a*a*b+a*a*c).sign()
    assert (5*b*c-10*a*b-3*c*c+5*a*c).sign()
    assert (3*b*b-5*b*c-5*a*b+10*a*c).sign()
    assert (10*b*c-5*a*b-5*a*c+3*a*a).sign()
print('42 ordered pair and 210 ordered triple guards (guarded raw16 and cubic pivot)')
for tr in combinations(range(6),3):
    T=tuple(clocks[i] for i in tr)
    p=hull((B(0),)+T)
    p1=polyI(p)
    p2=polyI([0]+p)
    f=tuple(at(p2,t)/at(p1,t) for t in T)
    sig=((f[1]-f[0])*(T[2]-T[0])-(f[2]-f[0])*(T[1]-T[0])).sign()
    assert sig
print('20 unordered all-proper triples have nonaffine exact double-primitive samples')
init_trips=tuple(zip(O.trips,O.brackets,(10**6,)*20))+tuple(
    ((i,j,6),v,10**8) for (i,j),v in zip(combinations(range(6),2),augmented,strict=True))
counts=[0]*10
for tr,boxes,scale in init_trips:
    R=O.rpoly(*(clocks[i] for i in tr))
    assert R[-1].sign() and R[0].sign()==1
    ds=disc(R).sign()
    assert ds and len(boxes)==(1 if ds<0 else 3)
    counts[0]+=len(boxes)
    for a0 in boxes:
        rz=O.ref(R,a0*(M//scale),(a0+1)*(M//scale),10**16)
        assert rz.sign() and all((rz-t).sign() for t in clocks)
        for i,j,k in permutations(tr):
            a=clocks[i]
            T=(B(1),clocks[j]/a,clocks[k]/a)
            z=rz/a
            Ds,L4,L5,Kz,rows=O.open_three(*T,z)
            wext=(range(6) if 6 in tr else (6,))
            for e in wext:
                if e in tr:continue
                r=clocks[e]/a
                if 6 in tr:
                    sig=two_early(T,Ds,rows,L4,L5,z,r,
                                  tuple(pos for pos,val in enumerate((i,j,k)) if val!=6))
                    counts[1+(sig+1)//2]+=1
                Q=fourth(T,Ds,L4,L5,r,z,Kz)
                C,L,A=Q
                assert A.sign() and C.sign()
                de=L*L-4*C*A
                s=de.sign()
                assert s
                counts[3+(s+1)//2]+=1
                if s<0:continue
                rt=de.sqrt()
                pos=tuple(pos for pos,v in enumerate((i,j,k,e)) if v!=6)
                n=tuple(clocks[v]/a for v in range(6) if v not in (i,j,k,e))
                assert len(pos)==len(n)==3
                for sd in (-1,1):
                    D=(-L+sd*rt)/(2*A)
                    assert D.sign()
                    v,t=after_four(T,Ds,rows,L4,L5,Kz,z,r,D,pos,n)
                    counts[5+(v+1)//2]+=1
                    for q0 in t:counts[7+(q0+1)//2]+=1
print('43 complete real first-ghost roots; two-early fourth, one-early fourth discriminant,')
print('first-later exterior and no-later actual fifth sign counts:',*counts)
assert counts[0]==43 and sum(counts[1:3])==504 and counts[3:5]==[162,474]
assert sum(counts[5:7])==948 and sum(counts[7:9])==2844 and counts[9]==0
