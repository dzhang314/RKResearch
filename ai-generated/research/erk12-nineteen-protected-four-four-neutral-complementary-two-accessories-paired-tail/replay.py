#!/usr/bin/env python3
"""All 40 fixed placements of the two positive Q-root terminal scores."""
for q,expected in ((479,155),(653,605),(1373,1310),(2029,1727)):
    def val(f,x):
        return sum(c*pow(x,i,q) for i,c in enumerate(f))%q
    def mul(a,b):
        r=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                r[i+j]=(r[i+j]+x*y)%q
        return r
    def hull(roots):
        f=[1]
        for a in roots: f=mul(f,[-a,1])
        return f
    def J(f):
        return [0]+[(v*pow(i+1,-1,q))%q for i,v in enumerate(f)]
    roots=[a for a in range(q) if val([-1,20,-120,300,-330,132],a)==0]
    assert len(roots)==5 and 0 not in roots and 1 not in roots and 132%q
    nodes=[0,*roots,1]; b={}
    for a in roots:
        L=hull([u for u in nodes if u!=a])
        b[a]=val(J(L),1)*pow(val(L,a),-1,q)%q
        assert b[a]
    total=1;n=0
    for p in roots:
        for z in roots:
            if p==z: continue
            P=hull([a for a in roots if a not in (p,z)])
            ID=J([0,0,p*p,-2*p,1])
            for last,pen in ((p,z),(z,p)):
                x,y=1-last,1-pen
                v=(-val(ID,last)*val(P,last)*b[last]*x**3+
                    val(ID,pen)*val(P,pen)*b[pen]*y*y*(2*y-3*x))%q
                assert v
                total=total*v%q;n+=1
    assert (n,total)==(40,expected)
    print(f"Exact split {q}: all {n} final score orientations, product {total}.")
