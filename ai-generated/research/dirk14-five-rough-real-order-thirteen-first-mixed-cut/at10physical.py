from at10method import *
from firstactual10 import bracks
def resolved(case,*args):
    old=calc8.__globals__['rootsin'];mb=bracks[case][1]
    try:
        calc8.__globals__['rootsin']=lambda p,b:old(p,mb)
        return calc8(*args,detail=True)
    finally:calc8.__globals__['rootsin']=old
def cuts14(a,disp=True):
    g0=a['g0'];z=a['z'];q=a['Q'];d0=a['d'];order=a['order'];b5=a['B5'];early=a['old']+list(order[:2]);late=[order[2]]+list(reversed(a['tail']));B7=P(hull(early));H6=P(hull(late));u=early[-1];v,aa,bb=late[:3];raw=[H6(t)/nz(q(t))for t in z];D=[a/nz(raw[-1])for a in raw];s=g0['s'];g=resolved(a["case"],*z,*D[:3],v,s);m1,m2,m3=g['m1'],g['m2'],g['m3'];N1,N2,N3=g['N1'],g['N2'],g['N3'];dr=g['pd'];E=g['E'];M1,M2,M3=g['mons'];S11,S12,S13=g['S11'],g['S12'],g['S13'];pi11,xpi,pi12,pi13,pure,pi14=[g[k]for k in ('pi11','xp11','pi12','pi13','pure','pi14')];p=g['pc']
    k1,k2=B7(z[0])*g['w'][0]*dr[0]*D[0]/q(z[0]),raw[-1];check([B7(t)*o*d*h/q(t)-k1 for t,o,d,h in zip(z,g['w'],dr,D)],'1e-81')
    S10=inter(z,[1/nz((t-u)*nn*d)for t,nn,d in zip(z,N1,dr)]);Ss14=[inter(z,[t**j*(v-t)/nz(nn*d)for t,nn,d in zip(z,N3,dr)])for j in range(2)]
    P10=add(xpi,pi11,-u);S2b=mul([-m3,O],S13);st=[(10,P10,M1,S11),(10,P10,M1,S10),(11,pi11,M1,S11),(11,xpi,M1,S11),(12,pi12,M2,S12),(12,pi12,M2,S2b),(13,pi13,M3,S13),(13,pure,M3,S13),(14,pi14,M3,Ss14[0]),(14,pi14,M3,Ss14[1])]
    e0=g['e'];e1=[v0/nz(aa-t)for v0,t in zip(e0,z)];e2=[v0/nz(bb-t)for v0,t in zip(e1,z)];w=[1/nz((u-O)*d)for u,d in zip(z,dr)];ll=dot(e2,w);bb0=dot([t*y for t,y in zip(z,e2)],w);nz(ll*ll+bb0*bb0);alp=[-bb0,ll]
    pi15=g['psi']([O],e1);pi16=inter(z,[y*pp(alp,t)for y,t in zip(e2,z)]);check([pp(pi16,O)],'1e-76')
    S15=inter(z,[(v-t)*(aa-t)/nz(nn*d)for t,nn,d in zip(z,N3,dr)]);S16=inter(z,[(v-t)*(aa-t)*(bb-t)/nz(nn*d)for t,nn,d in zip(z,N3,dr)])
    st.extend([(15,pi14,M3,S15),(15,pi15,M3,S15),(16,pi16,M3,S16),(16,pi16,M3,p)])
    from twoliteral import mod
    c,b,tab=a['c'],a['b'],a['a'];stages=a['rr'];gs=[pp(p,x)/q(x)if i in stages else Z for i,x in enumerate(c)];hidden=[Z,O]+[Z]*18
    leaf=[]
    for j,(end,pi,B,S)in enumerate(st):
        rc=E(pi,B,S);leaf.append(rc)
        if (j>1 or (j==1 and a["case"]=="A"))and j<8:nz(rc)
        else:check([rc],'1e-81')
        # Recover literal separated-support row and column, with the same physical ordering.
        cost,grade=(6,6)if end<=11 else((5,7)if end<=13 else((4,8)if end<=15 else(3,9)))
        er=[c[i]for i in stages if i<end];H=mul(B,S);qq=inter(er,[-q(t)*pp(H,t)/nz(pp(p,t))for t in er]);check(qq[grade-2:],'1e-70');qq=qq[:grade-2]
        if j==7:rho=mul([-O,O],q.coeffs())
        else:
            if end==14 or j==10:ct=[-pp(p,v)*a/k2 for a in hull(late[1:])]
            elif end==15:ct=[pp(p,v)*a/k2 for a in hull(late[2:])]
            elif end==16:ct=[-pp(p,v)*a/k2 for a in mul(alp,hull(late[3:]))]
            else:ct=[z0/k2 for z0 in mul(([-u,O]if end==10 else([Z,O]if j==3 else[O])),H6.coeffs())]
            rho,rem=mod(add(ct,mul(q.coeffs(),pi),-1),p);check(rem,'1e-78');assert len(rho)<=cost-2
        lv=[bw*(pp(pi,t)+gg*pp(rho,t))for t,bw,gg in zip(c,b,gs)];rv=[pp(H,t)+gg*pp(qq,t)for t,gg in zip(c,gs)];hid=rv[1];rv=[v-hid*hh for v,hh in zip(rv,hidden)]
        check(lv[end:]+rv[:end],'1e-65');check([dot(lv,[dot(rr,rv)for rr in tab])],'1e-47')
        if disp:print('actual ratio cut',end,j,rc.str(10))
    if disp:print('actual weighted ratio for virtual centers',*[v.str(10)for v in D[:3]])
    return locals()
if __name__=='__main__':cuts14(actualbridge())
