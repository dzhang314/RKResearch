"""Exact residue resultants for the actual second fixed failure at 13."""

from itertools import permutations

from exact_poly import (cross, determinant, marks, polynomials, quadratic,
                        quadratics_resultant, split_roots)


def run(p, expected):
    P,inv,inverse,resultant = polynomials(p)
    roots = split_roots(p)
    L = P([0,1])
    dig = [1]*4
    count = 0
    for u,W,Z,Y,T in permutations(roots,5):
        w,z,y,t = [x*inv(u) % p for x in (W,Z,Y,T)]
        polys,integral,card = marks(w,z,p,inv)
        q_w,b_z,f_y = polys(w)[1],polys(z)[2],polys(y)[3]
        i0,iw,iz,iy = [integral(x) for x in (1,w,z,y)]
        assert q_w and b_z and f_y and iy[3]
        H = [[P((iy[k]*jc[3]*inv(iy[3])-jc[k])*card(y,c))
              for c,jc in zip((1,w,z),(i0,iw,iz))] for k in range(3)]
        V = [[w-z,(z-1)*w,-(w-1)*z],
             [0,(z-1)*q_w,-(w-1)*polys(z)[1]],
             [0,0,-(w-1)*b_z]]
        J = [[h-L*v for h,v in zip(row,mark)] for row,mark in zip(H,V)]
        chi = determinant(J)
        assert chi.deg == 3 and chi[3] == (-determinant(V)) % p
        den,num_r,num_z = cross(J[1],J[2])
        rec = [resultant(chi,den % chi)]
        assert rec[0]
        di = inverse(den,chi)
        R,Zr = num_r*di % chi,num_z*di % chi

        def fit(x,k):
            return (P(-i0[k]*card(x,1))-R*(iw[k]*card(x,w))-Zr*(iz[k]*card(x,z))) % chi

        rho = -fit(y,3)*inv(iy[3]) % chi
        rec.append(resultant(chi,(R*Zr*rho) % chi))
        assert rec[-1]

        def donor(x,score):
            v = polys(x)
            return [(score*v[0]-1) % chi]+[score*g % chi for g in v[1:]]+[P(x-1)]

        vw,vz,vy = [donor(x,r) for x,r in zip((w,z,y),(R,Zr,rho))]
        fixed = determinant([list(c) for c in zip(vw,vz,vy,
                            [fit(t,k) for k in range(4)]+[0],integral(t)+[0])]) % chi
        rec.append(resultant(chi,fixed))
        assert rec[-1]
        i_y,i_z,i_w = [inverse(v[k],chi) for v,k in ((vy,3),(vz,2),(vw,1))]

        def head_reads(x):
            f = [fit(x,k) for k in range(4)]
            ny = f[3]*i_y % chi
            nz = (f[2]-ny*vy[2])*i_z % chi
            nw = (f[1]-ny*vy[1]-nz*vz[1])*i_w % chi
            return ((f[0]-nw*vw[0]-nz*vz[0]-ny*vy[0]) % chi,
                    (-nw*vw[4]-nz*vz[4]-ny*vy[4]) % chi)

        E,M = [quadratic(f,inv(2)) for f in zip(*(head_reads(x) for x in range(3)))]
        res = quadratics_resultant(E,M) % chi
        rec.append(resultant(chi,res))
        assert rec[-1]
        dig = [d*r % p for d,r in zip(dig,rec)]
        count += 1
    assert count == 120 and tuple(dig) == expected
    print(f"EXACT {p}: {count} ordered fixed quintuplets, all cubic roots; {dig}")


run(1373,(110,1240,649,807))
run(1489,(405,1451,413,95))
