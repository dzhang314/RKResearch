"""Signed physical contact checks and original size-eleven mixed read."""
from tableau import build,I,mul,val,ar,dot,zr,nz,Z,O
from rooted import graft,multi,phi_stage,phi_vec,density,size,key

def verify(name,make,calc):
    A,b,R=build()
    D,Q,old,mu,U,LP,raw,lam,Vs,Us,B,d=R
    T=make(8)
    phi=calc(A)
    nz7=0;witness=None
    for n in range(1,9):
        for t in T[n]:
            v=phi(t);q=[dot(z,v[:15])for z in Q]
            p=[dot(row,v[:15])for row in D]
            f=[v[15+i]-val(p,c)for i,c in enumerate(raw)]
            zr(f[2])
            if n<=7:zr(dot(B[2][:2],f[:2]))
            if n<=6:
                for x in f+q[0 if n<6 else 2:]:zr(x)
                for j,x in enumerate(p):zr(x-(ar(n)/density(t)if j==n-1 else Z))
            if n==7:
                # Literal marks: this combines original size-7..11 rooted
                # elementary errors, not merely coefficients of the model.
                def E(t0):return dot(b,phi(t0))-O/density(t0)
                def term(m,k):return tuple(sorted((t,)+((),)*k)) if m else tuple(sorted(t+((),)*k))
                from math import comb
                crossed=sum((-1)**k*comb(3,k)*E(term(1,k))for k in range(4))
                crossed-=sum((-1)**k*comb(4,k)*E(term(0,k))for k in range(5))/4
                pi=dot(lam,[(1-c)**3*dot([q0[i]for q0 in Vs],q)
                            for i,c in enumerate(raw)])-sum(v0*I(mul([O,-3*O,3*O,-O],P),O,O)
                                                            for v0,P in zip(q,LP,strict=True))
                val0=dot(d[3],f)+pi-13*U["eps12"]*p[8]/36
                zr(crossed-val0)
                zr(crossed+U["next"][0]*p[8])
                if 0 not in p[8]:
                    nz(crossed);nz7+=1
                    if witness is None or key(t)<witness[0]:
                        witness=(key(t),crossed)
    assert nz7>0
    print(name,"200 original profiles through eight; w quiet, true signed profile read zero through seven")
    print(name,"48 genuine size-seven mixed contexts; degree-eight active:",nz7,
          "first original weighted obstruction",witness[0],witness[1].str(20))

if __name__=="__main__":
    verify("graft + scalar",graft,phi_stage)
    verify("multisets + vectors",multi,phi_vec)
