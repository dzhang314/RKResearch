from poleone import *
def support():
    bx,g=center();z=g['z'];w=g['w'];D=g['D'];s=g['s'];m1,m2,m3=g['m1'],g['m2'],g['m3'];p=g['pc'];pe=P(p);dr=g['pd'];N1=g['N1'];E=g['E'];M1,M2,M3=g['mons'];pi11,xp11,pi12,pi13,pure=[g[k]for k in('pi11','xp11','pi12','pi13','pure')];S11,S12,S13=[g[k]for k in('S11','S12','S13')];z0=Z;o=O;cc=[hull(z[:j]+z[j+1:])for j in range(4)]
    def rec(row):
        vals=[E(row,M1,c)/(vv*nn)for c,vv,nn in zip(cc,dr,N1)];a=inter(z,vals);check([a[3]],'1e-83');return a[:3]
    A0,A1=rec(pi11),rec(xp11);F=add(A1,[z0]+A0,-1);nz(F[3]);u=rt(P(F),'.034','.050',650);nz(P(F).derivative()(u));[nz(u-t)for t in z];nz(pp(S12,m3));nz(g['A0']**2+g['A1']**2)
    stage10=add(xp11,pi11,-u);S10=inter(z,[1/((t-u)*N*de)for t,N,de in zip(z,N1,dr)]);more=mul([-m3,o],S13);sg=[(10,stage10,M1,S11),(10,stage10,M1,S10),(11,pi11,M1,S11),(11,xp11,M1,S11),(12,pi12,M2,S12),(12,pi12,M2,more),(13,pi13,M3,S13),(13,pure,M3,S13)]
    tests=[E(l,M,S)for _,l,M,S in sg];check(tests,'1e-64')
    # Interior cubic and common-pole support: two physical stages at s play different roles.
    r0=[s*x for x in rt0];pole,mid=earlypole(g,u);Q=P([-pole,o]);early=r0+mid+[u];B7=P(hull(early));ks=[B7(x)*wi*dv*gr/Q(x)for x,wi,dv,gr in zip(z,w,D,dr)];check([v-ks[0]for v in ks],'1e-73');nz(ks[0])
    sg0=[om*B7(x)for om,x in zip(w,z)];extra=[]
    for k in range(3):
        if (sg0[k]>0)!=(sg0[k+1]>0):extra.append((3*z[k]+2*z[k+1])/5)
    extra.extend([A(t)for t in ['.016','.976','.067'][:3-len(extra)]])
    B10=P(hull(early+extra));sf=inter(z,[-Q(x)**2/nz(om*de*B10(x))for x,om,de in zip(z,w,dr)]);nz(sf[3]);late=[rt(P(sf),z[j],z[j+1],680)for j in range(3)];suf=extra+late;G=P(hull(early+suf));H6=P(hull(suf));kap=1/sf[3];sb=[H6(x)/(Q(x)*d)for x,d in zip(z,D)];check([q-sb[0]for q in sb],'1e-76');nz(sb[0]);bm=[kap*Q(x)**2/(pe(x)*G.derivative()(x))for x in early+suf];wk=g['W'];c=[z0,s*rt0[1],*r0,s,*mid,m1,u,m2,m3,*suf,o];brow=[wk[0],z0,*bm[:3],wk[1],*bm[3:6],wk[2],bm[6],wk[3],wk[4],*bm[7:],wk[5]]
    assert len(c)==len(brow)==20 and all(z0<x<o for x in c[1:-1]);[nz(a-b)for i,a in enumerate(early+suf)for b in (early+suf)[:i]];[nz(x-t)for x in z for t in c];nz(pp(p,pole));[nz(Q(x))for x in c+z];[nz(q)for q in wk];[nz(q)for q in bm]
    rf=set([2,3,4,6,7,8,10,*range(13,19)]);gf=[pe(t)/Q(t) if i in rf else z0 for i,t in enumerate(c)]
    # Independently assemble every original position and check the support of the two factors.
    # The hidden coordinate is freely canceled; it is also of zero output weight.
    for ii,(cut,row,M,S)in enumerate(sg):
        l,r=(6,6)if cut in(10,11)else(5,7);H=mul(M,S);er=[c[i]for i in sorted(rf)if i<cut];right=inter(er,[-Q(t)*pp(H,t)/pe(t)for t in er]);check(right[r-2:],'1e-56');q=right[:r-2]
        if ii==7:rpoly=mul([-o,o],[-pole,o])
        else:
            alpha=[o]if ii in(2,4,5,6) else ([z0,o]if ii==3 else[-u,o]);num=add([a/sb[0]for a in mul(H6.coeffs(),alpha)],mul([-pole,o],row),-1)
            drv,num0=__import__('twoliteral').mod(num,p);check(num0,'1e-55');rpoly=drv;assert len(rpoly)<=l-2
        Lrow=[B*(pp(row,t)+gg*pp(rpoly,t))for t,B,gg in zip(c,brow,gf)];Rvec=[pp(H,t)+gg*pp(q,t)for t,gg in zip(c,gf)];hh=[z0,rt0[1]**3/6]+[z0]*18; hcor=Rvec[1]/nz(hh[1]);Rvec=[v-hcor*hi for v,hi in zip(Rvec,hh)]
        check(Lrow[cut:]+Rvec[:cut],'1e-42');check([dot([om*pp(row,t)for om,t in zip(wk,g['nodes'])],[pp(pri(H),t)for t in g['nodes']])-tests[ii]],'1e-60')
    # The weighted support identity, all cut interpolation pivots, and scalar quadrature.
    check([dot(brow,[t**j for t in c])-o/(j+1)for j in range(14)],'1e-64')
    print('all 8 actual cut pairings; maximum outward scalar residual',max(abs(t).upper()for t in tests).str(8))
    print('seventh early rough and cubic slope',u.str(12),P(F).derivative()(u).str(9),'three interposed roughs',*[t.str(9)for t in mid])
    assert wk[1]<0 and all(t>0 for j,t in enumerate(wk)if j!=1)
    print('ten scalar weights, only the one at measured s is negative; all twenty physical clocks in [0,1]; one measured/rough and one hidden/rough coincidence; thirteen distinct rough clocks')
    return locals()
if __name__=='__main__':support()
