"""Original all-child low truth and two separate rooted feed tests."""
from core import dot,ar,Z,O,val,zr,rank
from ingress import OLDIDX,build
from rooted import graft,multi,phi_stage,phi_vec,size,density,key

def checker(name,enum,compute):
    A,b,other=build()
    D,Q,old,mu,nod,data,EX,LP,Vs,Us,B,ds=other
    h,e,z,w,a,c,_,_,xi,K9,*_=data
    raw=[a,c,w,O]
    assert len(A)==19 and len(b)==19
    assert all(0 not in t for t in b[-4:])
    assert all(0 not in val(K9,x)for x in (a,c,O))
    assert B[2][0]<0<B[2][1]
    T=enum(9)
    phi=compute(A)
    lr=[];lowm=[];late=[]
    for n in range(1,7):
        for t in T[n]:
            v=phi(t)
            lr.append(v[:15])
            q=[dot(row,v[:15])for row in Q]
            lowm.append(q[:2])
            for z0 in q[0 if n<6 else 2:]:
                zr(z0)
            p=[dot(row,v[:15])for row in D]
            for j,x in enumerate(p):
                zr(x-(ar(n)/density(t) if j==n-1 else Z))
            for j,x in enumerate(raw):
                zr(v[15+j]-val(p,x))
            for x,j in zip(old,OLDIDX,strict=True):
                zr(v[j]-ar(n)*x**(n-1)/density(t))
            zr(dot(b,v)-O/density(t))
    assert len(lr)==37 and rank(lr[:17])==8 and rank(lr)==11
    assert rank(lowm)==2
    sep=0
    sepp=None
    for t in T[6]:
        lo=[dot(row,phi(t)[:15])for row in Q[:2]]
        incA=[dot(A[15+j],phi(t)[:len(A[15+j])])for j in range(4)]
        for j,x in enumerate(raw):
            zr(incA[j]-x**6/density(t)-dot([Us[k][j]for k in (0,1)],lo))
        for m in range(3):
            u=tuple(sorted((t,)+((),)*m))
            v=phi(u)
            assert size(u)==7+m
            p=[dot(row,v[:15])for row in D]
            for i,c0 in enumerate(old):
                zr(val(p,c0)-c0**m*(c0**6/density(t)-dot([val(LP[k],c0)for k in (0,1)],lo)))
            f=[v[15+j]-val(p,x)for j,x in enumerate(raw)]
            L7=dot([LP[k][7] for k in (0,1)],lo)
            for j in (0,1):
                zr(f[j]+(val(K9,raw[j])*L7 if m==2 else Z))
            zr(f[2])
            zr(dot(B[2][:2],f[:2]))
            zr(dot(ds[2][:2],f[:2]))
            if m==2 and all(0 not in z0 for z0 in f[:2]):
                sep+=1
                if sepp is None:
                    sepp=(key(u),f[0],f[1])
            late.append(u)
    assert len(late)==len(set(late))==60 and sep>0
    print(name,"37 original lower inputs; exact stage truth; head ranks 8/11; two actual size-six modes")
    print(name,"60 marked lower parents, two individually checked feeds, 20 literal degree-nine remainders;",
          sep,"nonzero pairs")
    print(name,"first nonzero degree-nine pair",sepp[0],sepp[1].str(15),sepp[2].str(15))

if __name__=="__main__":
    checker("graft + scalar",graft,phi_stage)
    checker("multisets + vectors",multi,phi_vec)
