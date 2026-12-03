#!/usr/bin/env python3
"""Fixed forward/backward first-four-score gate, literal silent first Q."""
from itertools import permutations

for q,expected in ((479,(131,213)),(653,(190,63)),(1373,(1019,653)),
                   (2029,(1051,857))):
    def inv(a):
        return pow(a%q,-1,q)
    def val(f,x):
        return sum(c*pow(x,i,q) for i,c in enumerate(f))%q
    def mul(f,g):
        r=[0]*(len(f)+len(g)-1)
        for i,x in enumerate(f):
            for j,y in enumerate(g):
                r[i+j]=(r[i+j]+x*y)%q
        return r
    def hull(values):
        f=[1]
        for a in values: f=mul(f,[-a,1])
        return f
    def J(f):
        return [0]+[c*inv(i+1)%q for i,c in enumerate(f)]
    def interp(x,anchors,ys):
        v=0
        for j,y in enumerate(anchors):
            L=hull(anchors[:j]+anchors[j+1:])
            v+=ys[j]*val(L,x)*inv(val(L,y))
        return v%q
    D=[-1,20,-120,300,-330,132]
    roots=[a for a in range(q) if val(D,a)==0]
    assert len(roots)==5 and 0 not in roots and 1 not in roots and 132%q
    all_nodes=[0,*roots,1]; weight={}
    for a in roots:
        L=hull([x for x in all_nodes if x!=a])
        weight[a]=val(J(L),1)*inv(val(L,a))%q
        assert weight[a]
    G=J([0]+D)
    assert all(val(G,z) for z in roots)
    products=[1,1]; counts=[0,0]
    for a in roots:
        Fa=mul([0,132],hull([p for p in roots if p!=a]))
        integrals=[J(Fa),J(J(Fa)),J(J(J(Fa)))]
        for z in roots:
            if z==a: continue
            for P in permutations([p for p in roots if p not in (a,z)]):
                for seq in ((a,z,*P),(a,P[0],z,P[1],P[2])):
                    _,b,c,d,e=seq
                    def R(j,x):
                        L=seq[:j]
                        vals=[-val(integrals[j-1],k)*inv(val(G,k)) for k in L]
                        return (val(integrals[j-1],x)+val(G,x)*interp(x,L,vals))%q
                    x,y,v=1-e,1-d,1-c
                    Ox=-weight[e]*x*x*inv(2)%q
                    Oy=weight[d]*y*y*(y*inv(x)-3*inv(2))%q
                    if c==z:
                        Ov,k=0,1
                    else:
                        Ov,k=-(Oy*R(1,d)+Ox*R(1,e))*inv(R(1,c))%q,0
                    target=(weight[c]*v*v*(v*inv(3)-x*inv(2))-x*Ov*inv(3))%q
                    gate=(weight[d]*y*(y-x)*R(3,d)-target*R(2,c))%q
                    assert gate
                    products[k]=products[k]*gate%q
                    counts[k]+=1
    assert counts==[120,120] and tuple(products)==expected
    print(f"Exact split {q}: both 120-way positions, products {tuple(products)}.")
