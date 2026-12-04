from jointlatecuts import *
from itertools import combinations
def support13():
    g,F=center8();z,D,w,p,dr=[g[k]for k in ('z','D','w','pc','pd')];s=g['s'];m1,m2,m3=[g[k] for k in ('m1','m2','m3')];v=g['v'];u=rt(P(F),'-.79','-.76',650);nz(P(F).derivative()(u))
    def integ(a):return pp(pri(a),s)
    xs=[Z,O];sx=[s,-O]
    def ep(c):return [integ(mul(sx,c)),integ(mul(xs,c))]
    pa,pb=ep(p)
    def crit(B):
        a,b=ep(B);return [p[0]*a-B[0]*pa,pp(p,s)*b-pp(B,s)*pb]
    a,b=O/4,5*O/8;B=hull([a,b]);f0,f1,f2=[crit([Z]*j+B)for j in range(3)]
    pq=M([[f0[j],f1[j]]for j in range(2)]);nz(pq.det());r=pq.solve(M([[-t]for t in f2])).entries()+[O];early4=[a,b]+rootsin(r,[('.13','.14'),('.42','.43')]);B4=hull(early4);nz(B4[0]);nz(pp(B4,s));check(crit(B4),'1e-119')
    mu=[1/nz(om*dv*de*(zz-u)*pp(B4,zz))for zz,om,dv,de in zip(z,w,D,dr)];c0,c1=inter(z,mu),inter(z,[t*w for t,w in zip(z,mu)]);t=c1[3]/nz(c0[3]);c2=add(c1,c0,-t);check(c2[3:],'1e-116');nz(c2[2]);early2=rootsin(c2[:3],[('.015','.035'),('.61','.626')]);Q=[-t,O];early=early4+early2+[u];B7=hull(early);k1v=[pp(B7,x)*dd*nn*vv/pp(Q,x)for x,dd,nn,vv in zip(z,dr,w,D)];k1=nz(k1v[0]);check([a-k1 for a in k1v],'1e-116')
    lateg=latecuts(g);aa,bb=lateg['a'],lateg['b'];three=[v,aa,bb];B3=hull(three);rb=inter(z,[dv*pp(Q,x)/pp(B3,x)for x,dv in zip(z,D)]);nz(rb[3]);late=three+rootsin(rb,[('-.075','-.065'),('.369','.377'),('.625','.632')]);H6=hull(late);k2v=[pp(H6,x)/nz(pp(Q,x)*dv)for x,dv in zip(z,D)];k2=nz(k2v[0]);check([a-k2 for a in k2v],'1e-115');kap=-k1*k2
    rough=early+late;G=P(hull(rough));pe=P(p);W=g['W'];bw=[kap*pp(Q,x)**2/nz(pe(x)*G.derivative()(x))for x in rough];meas=[Z,s,m1,m2,m3,O]
    for a,b in combinations(rough+list(z)+meas+[t],2):nz(a-b)
    for x in rough:nz(pp(p,x));nz(pp(Q,x))
    for x in bw+W:nz(x)
    # A real hidden coordinate is a placeholder here. No rough rows are assumed solved.
    rstage=[2,3,4,5,7,8,10,13,14,15,16,17,18];mstage=[0,6,9,11,12,19]
    c=[Z]*20;bwfull=[Z]*20;gg=[Z]*20
    for i,x,k in zip(rstage,rough,bw):c[i]=x;bwfull[i]=k;gg[i]=pp(p,x)/pp(Q,x)
    for i,x,k in zip(mstage,meas,W[:6]):c[i]=x;bwfull[i]=k
    c[1]=O*2/5;hh=[Z,O]+[Z]*18
    for i in range(14):check([dot(bwfull,[x**i for x in c])-O/(i+1)],'1e-101')
    for i in range(11):check([dot(bwfull,[g*x**i for x,g in zip(c,gg)])],'1e-101')
    for i in range(8):check([dot(bwfull,[g*g*x**i for x,g in zip(c,gg)])],'1e-101')
    sites=[Z]+early4+[s];wt=[integ(hull(sites[:i]+sites[i+1:]))/nz(pp(hull(sites[:i]+sites[i+1:]),x))for i,x in enumerate(sites)]
    ff=[Z]+[pp(p,x)for x in early4]+[Z];check([dot(wt,ff),dot(wt,[x*f for x,f in zip(sites,ff)])]+[dot(wt,[x**i for x in sites])-s**(i+1)/(i+1)for i in range(6)],'1e-120')
    M1,M2,M3=g['mons'];N1,N2,N3=g['N1'],g['N2'],g['N3'];E=g['E'];S11,S12,S13=[g[k]for k in ('S11','S12','S13')];pi11,xpi,pi12,pi13,pure,pi14=[g[k]for k in ('pi11','xp11','pi12','pi13','pure','pi14')]
    S10=inter(z,[1/nz((x-u)*n*d)for x,n,d in zip(z,N1,dr)]);S14=[inter(z,[x**j*(v-x)/nz(n*d)for x,n,d in zip(z,N3,dr)])for j in range(2)];S12b=mul([-m3,O],S13)
    s10=add(xpi,pi11,-u);st=[(10,s10,M1,S11),(10,s10,M1,S10),(11,pi11,M1,S11),(11,xpi,M1,S11),(12,pi12,M2,S12),(12,pi12,M2,S12b),(13,pi13,M3,S13),(13,pure,M3,S13),(14,pi14,M3,S14[0]),(14,pi14,M3,S14[1])]
    e0=g['e'];e1=lateg['e1'];He=[1/nz((x-O)*de)for x,de in zip(z,dr)];e2=[q/nz(bb-x)for x,q in zip(z,e1)];ll=dot(e2,He);lc=dot([x*q for x,q in zip(z,e2)],He);alp=[-lc,ll];nz(ll*ll+lc*lc)
    pi15=lateg['anchored'](e1);pi16=inter(z,[v*pp(alp,x)for x,v in zip(z,e2)]);check([pp(pi16,O)],'1e-97')
    S15=inter(z,[(v-x)*(aa-x)/nz(nn*de)for x,nn,de in zip(z,N3,dr)]);S16=inter(z,[(v-x)*(aa-x)*(bb-x)/nz(nn*de)for x,nn,de in zip(z,N3,dr)])
    st.extend([(15,pi14,M3,S15),(15,pi15,M3,S15),(16,pi16,M3,S16),(16,pi16,M3,p)])
    from twoliteral import mod
    residual=[]
    for j,(end,pi,B,S)in enumerate(st):
        l,r=(6,6)if end<=11 else ((5,7)if end<=13 else((4,8)if end<=15 else (3,9)));er=[x for ix,x in zip(rstage,rough)if ix<end]
        H=mul(B,S);q=inter(er,[-pp(Q,x)*pp(H,x)/pp(p,x)for x in er]);check(q[r-2:],'1e-91');q=q[:r-2]
        if j==7:rho=mul([-O,O],Q)
        else:
            if end==14 or j==10:T=[-pp(p,v)*a/k2 for a in hull(late[1:])]
            elif end==15:T=[pp(p,v)*a/k2 for a in hull(late[2:])]
            elif end==16:T=[-pp(p,v)*a/k2 for a in mul(alp,hull(late[3:]))]
            else:
                alpha=([-u,O]if end==10 else([Z,O]if j==3 else[O]));T=[a/k2 for a in mul(alpha,H6)]
            rho,rem=mod(add(T,mul(Q,pi),-1),p);check(rem,'1e-89');assert len(rho)<=l-2
        ll=[b*(pp(pi,x)+k*pp(rho,x))for x,b,k in zip(c,bwfull,gg)];rr=[pp(H,x)+k*pp(q,x)for x,k in zip(c,gg)];rhid=rr[1];rr=[x-rhid*h for x,h in zip(rr,hh)]
        check(ll[end:]+rr[:end],'1e-79');rr0=E(pi,B,S);check([rr0],'1e-82');residual.append(abs(rr0).upper())
    print('four early roughs, first measured7, seventh early rough',*[x.str(10)for x in early4],s.str(9),u.str(10))
    print('early quadratic / pole, late six',*[w.str(10)for w in early2+[t]+late]);print('literal early quadrature two zero marks and degree five; 14 support pairings through physical stage 16; maximum scalar residual',max(residual).str(8))
    return locals()
if __name__=='__main__':support13()
