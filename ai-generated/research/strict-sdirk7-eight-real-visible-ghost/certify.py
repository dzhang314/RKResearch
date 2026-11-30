#!/usr/bin/env python3
"""Fixed full-degree residue certificates, with a separate Sylvester determinant."""
from causal import Field, selected_cases, exact_coeffs
import argparse

# Slice, prime, exact degrees after the guarded z factors and fixed reduction.
TESTS = {
    'live-1-ZZ': (11, 0, 0), 'live-2-ZZ': (11, 6, 14), 'live-3-ZZ': (11, 6, 14),
    'live-1-ZA': (11, 0, 0), 'live-2-ZA': (11, 6, 14), 'live-3-ZA': (11, 6, 14),
    'live-1-AZ': (13, 3, 9), 'live-2-AZ': (11, 9, 23), 'live-3-AZ': (11, 9, 23),
    'live-1-AA': (11, 3, 9), 'live-2-AA': (11, 9, 23), 'live-3-AA': (11, 9, 23),
    'clean-three-AZ': (19, 6, 14), 'clean-three-AA': (19, 6, 14),
}

def sylvester_det(K, p, q):
    m, n = len(p)-1, len(q)-1
    d=m+n
    # Columns are the images of 1,X,... through the two multiplication maps.
    A = [[K.zero for _ in range(d)] for _ in range(d)]
    for j in range(n):
        for i,a in enumerate(p):
            A[i+j][j]=a
    for j in range(m):
        for i,a in enumerate(q):
            A[i+j][n+j]=a
    a0=K.one
    for j in range(d):
        h=next((i for i in range(j,d) if A[i][j]!=K.zero),None)
        if h is None:return K.zero
        if h!=j:
            A[h],A[j]=A[j],A[h]
            a0=K.sub(K.zero,a0)
        pivot=A[j][j]
        a0=K.mul(a0,pivot)
        ip=K.inv(pivot)
        for i in range(j+1,d):
            if A[i][j] == K.zero:continue
            w=K.mul(A[i][j],ip)
            A[i]=[K.sub(a,K.mul(w,b)) for a,b in zip(A[i],A[j])]
    return a0

def plus(K,p,q,minus=False):
    z=K.zero
    w=K.sub if minus else K.add
    return K.norm([w(p[i] if i<len(p) else z,q[i] if i<len(q) else z)
                   for i in range(max(len(p),len(q)))])

def times(K,p,q):
    r=[K.zero]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):
            r[i+j]=K.add(r[i+j],K.mul(a,b))
    return K.norm(r)

def division(K,p,q):
    r=K.norm(p)
    iq=K.inv(q[-1])
    out=[K.zero]*max(0,len(r)-len(q)+1)
    while r and len(r)>=len(q):
        j=len(r)-len(q)
        a=out[j]=K.mul(iq,r[-1])
        for i,b in enumerate(q):
            r[j+i]=K.sub(r[j+i],K.mul(a,b))
        r=K.norm(r)
    return K.norm(out),r

def bezout(K,p,q):
    a,b=p,q
    U0,U1,V0,V1=[K.one],[],[],[K.one]
    while b:
        h,r=division(K,a,b)
        U0,U1=U1,plus(K,U0,times(K,h,U1),minus=True)
        V0,V1=V1,plus(K,V0,times(K,h,V1),minus=True)
        a,b=b,r
    assert len(a)==1
    ai=K.inv(a[0])
    U=[K.mul(c,ai) for c in U0]
    V=[K.mul(c,ai) for c in V0]
    assert plus(K,times(K,p,U),times(K,q,V))==[K.one]
    return U,V

def produce():
    seen=set()
    for name,var,dim,H,K in selected_cases():
        assert name not in seen
        seen.add(name)
        p,a,b=TESTS[name]
        assert len(exact_coeffs(H,var,dim))==a+1
        assert len(exact_coeffs(K,var,dim))==b+1
        field=Field(p,dim)
        A,B=(field.root_columns(F,var) for F in (H,K))
        assert (len(A)-1,len(B)-1)==(a,b), (name,'leading degree drop')
        det=sylvester_det(field,A,B)
        assert det!=field.zero,(name,'singular')
        C,D=bezout(field,A,B)
        print(f'{name:15} p={p:2} period={dim} dg=({a:2},{b:2}) det={list(det)} |U,V|=({len(C)},{len(D)})')
        yield name,p,dim,A,B,C,D
    assert seen==set(TESTS)

def lean_list(data):
    if isinstance(data,int):return str(data)
    return '['+', '.join(lean_list(t) for t in data)+']'

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--lean-data', metavar='PATH')
    a=ap.parse_args()
    data=list(produce())
    if a.lean_data:
        with open(a.lean_data,'w') as f:
            f.write('module\n\npublic import VisibleGhostScalar\n\n@[expose] public section\n\nnamespace SDIRK7VisibleGhost\n')
            f.write('set_option maxRecDepth 25000\nset_option maxHeartbeats 0\n')
            for name,p,dim,A,B,C,D in data:
                ident=name.replace('-','_')
                f.write(f'\n-- {name}: exact-degree {len(A)-1} / {len(B)-1}.\n')
                f.write('def '+ident+' : Case := ⟨'+', '.join(lean_list(x) for x in [p,dim,A,B,C,D])+'⟩\n')
                f.write(f'theorem {ident}_check : check {ident} = true := by decide +kernel\n')
                f.write(f'#print axioms {ident}_check\n')
            f.write('\nend SDIRK7VisibleGhost\n')
