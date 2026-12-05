from inletat import *
from firstactual10 import cert10
from tableau import regadj
from twotable import original
from itertools import permutations
def pcomp(p,a,b):
    r=P([]);ax=P([a,b])
    for t in reversed(p):r=r*ax+t
    return r
def detmat(a):
    return M(a).det()
def actualbridge(orig=False,case="A"):
    cfg,vars,hc=cert10(case);hp=inlet_at(cfg['H']);g0=hp['g0'];p=P(g0['pc']);z=g0['z'];W=g0['W'];om=g0['w'];pole=hp['pole'];x=hp['x'];Q=P([-pole,O]);old=[v*x for v in hp['rs']];B5=P(hull(old));th=cfg['theta'];mu=[O]
    for j in range(1,7):mu.append(mu[-1]*j/(th+j))
    bz=pcomp(p.coeffs(),O,-O);bd=P([q*mu[i+1]for i,q in enumerate(bz.coeffs())]);d=cfg['d'];check([bd(d)],'1e-110');nz(bd.derivative()(d));pb=pcomp(p.coeffs(),O,-d);qb=pcomp(Q.coeffs(),O,-d);vs=[(1-a)/d for a in z];K=P([sum((pb[j]*mu[j-i]for j in range(i+1,5)),Z)for i in range(4)])
    n0=[-v*qb(v)/nz(K(v))for v in vs];hpre=P(inter(vs,n0));H=hpre-pb*(hpre(O)/nz(pb(O)));nz(H[4]);cubic,rem=divmod(H,P([-O,O]));check(rem.coeffs(),'1e-110')
    quad,rem=divmod(cubic,P([-9*O/20,O]));check(rem.coeffs(),'1e-104');
    if case=="A":u0,u2=rootsin(quad.coeffs(),[('.44','.442'),('.865','.869')]);ur=[u0,9*O/20,u2,O]
    else:
        u1,u2=rootsin(quad.coeffs(),[(".466",".47"),(".833",".838")]);ur=[9*O/20,u1,u2,O]
    def D5(w):
        nj=[Z,-K(w)/nz(pb(w))]
        for j in range(1,5):nj.append(w*nj[-1]+mu[j])
        return detmat([[nj[j],mu[j],mu[j+1],nj[j+1]/(j+1)]for j in range(1,5)])
    w=cfg['w'];check([D5(w)],'1e-110')
    # Genuine fifth-site rank, and a simple root of the cleared determinant.
    def detp(rows):
        if len(rows)==1:return rows[0][0]
        return sum(((-1)**j*val*detp([v[:j]+v[j+1:]for v in rows[1:]])for j,val in enumerate(rows[0])),P([]))
    X=P([Z,O]);JT=[P([]),-K]
    for j in range(1,5):JT.append(X*JT[-1]+mu[j]*pb)
    Dpoly=detp([[JT[j],P([mu[j]]),P([mu[j+1]]),JT[j+1]*(O/(j+1))]for j in range(1,5)])
    nz(Dpoly.derivative()(w));n=[Z,-K(w)/nz(pb(w))]
    for j in range(1,5):n.append(w*n[-1]+mu[j])
    rank5=nz(M([[n[j],mu[j],mu[j+1]]for j in (1,2,3)]).det())
    nz(Dpoly.derivative()(w));check([Dpoly(w)],'1e-110')
    H4=P(hull(ur));act=[sum((t**j*qb(t)/nz(pb(t)*H4.derivative()(t))for t in ur),Z)for j in range(1,6)]
    nz(act[0]);check([v-mu[j]*act[0]/mu[1]for j,v in enumerate(act,1)],'1e-95')
    tail=[1-d*t for t in ur+[w]];R10=B5*P(hull(tail));qq=P(inter(z,[-Q(t)**2/nz(ww*p.derivative()(t)*R10(t))for t,ww in zip(z,om)]));nz(qq[3]);kap=O/qq[3]
    fresh=rootsin(qq.coeffs(),[('.128','.135'),('.415','.428'),('.616','.63')] if case=='A' else [('.068','.075'),('.392','.399'),('.628','.633')]);rough=old+fresh+tail;allre=rough+g0['nodes']+[pole]
    for l,r in combinations(allre,2):nz(l-r)
    GH=P(hull(rough));wrough=lambda u:kap*Q(u)**2/nz(p(u)*GH.derivative()(u))
    # Physical first five roughs and s unchanged. Two compensators are in the two early open slots, one immediately before the five prescribed terminal roughs.
    rr=[2,3,4,5,6,8,10,13,14,15,16,17,18];rm=[0,7,9,11,12,19]
    def arrange(order):
        a,b0,c=order
        rfcoords=old+[a,b0,c]+list(reversed(tail));C=[Z]*20;bn=[Z]*20;marks=[Z]*20;rh=[Z]*20
        for j,u in zip(rr,rfcoords):C[j]=u;bn[j]=wrough(u);marks[j]=p(u)/(27*hp['h12']['P1'])
        for j,u,T in zip(rm,g0['nodes'][:6],W[:6]):C[j]=u;bn[j]=T
        C[1]=2*x/3;rh[1]=hp['h'][1];marks[1]=hp['f'][1];cn=[t/x for t in C];gn=[m/nz(t-hp['tau'])if j in rr else Z for j,(t,m)in enumerate(zip(cn,marks))];yy=[1-t for t in C];Sn=[];Tn=[]
        for t,f,h,gg in zip(cn,marks,rh,gn):
            Sn.append([t**j for j in range(6)]+[h,f,t*f]);Tn.append([t,t*t/2,t**3/3,t**4/4+hp['a3']*f,t**5/5+hp['bb'](t)*f,t**6/6+gg*hp['U'](t),f,hp['ll'](t)*f,gg*hp['V'](t)])
        a0=[row[:8]+[Z]*12 for row in hp['R'][:8]];S=list(map(list,zip(*Sn)));MC=M([v[:9]for v in S]);nz(MC.det())
        for j,t in enumerate(Tn[1]):Tn[1][j]=dot(a0[1],S[j])
        T=list(map(list,zip(*Tn)))
        for i in range(8,20):a0.append(MC.solve(M([[v[i]]for v in T])).entries()+[Z]*11)
        a0=[[t*x for t in row]for row in a0];check([dot(row,v)-x*t[i]for i,row in enumerate(a0)for v,t in zip(S,T)],'1e-78')
        L,TT=regadj(C,bn,gn,7)
        def read(l):return [dot(l,r)for r in zip(*a0)]
        def nul(v,e='1e-65'):check(v,e)
        res=[[p-v for v,p in zip(read(l),t)]for l,t in zip(L,TT)];nul([dot(q,dif)for q in S for dif in res]);LM=M([l[-7:]for l in L]);nz(LM.det());da=LM.solve(M(res)).tolist()
        for i,row in enumerate(da,13):
            nul(row[i+1:])
            for j in range(i+1):a0[i][j]+=row[j]
        extras=[[b*y**5 for b,y in zip(bn,yy)],[b*r*y*y for b,r,y in zip(bn,gn,yy)]]
        extt=[[b*y**6/6 for b,y in zip(bn,yy)],[Z]*20]
        VS=S+[[t**6 for t in cn],[t*t*f for t,f in zip(cn,marks)],gn];F12=M([v[:12]for v in VS]);E9=M([v[-9:]for v in L+extras]);nf=nz(F12.det());ne=nz(E9.det())
        rd=[[v-z for v,z in zip(read(l),t)]for l,t in zip(extras,extt)];nul([dot(dif,q)for dif in rd for q in S]);mU=E9.solve(M([[Z,Z]]*7+[[O,Z],[Z,O]]));mV=F12.solve(M([[Z,Z]]*9+[[-dot(dif,q)for dif in rd]for q in VS[9:]])).transpose();aU=(mU*mV).tolist()
        for i,r0 in enumerate(aU,11):
            for j,z0 in enumerate(r0):a0[i][j]+=z0
        assert all(r0[j].is_zero()for i,r0 in enumerate(a0)for j in range(i+1,20));nul([dot(r0,q)-x*t[i]for i,r0 in enumerate(a0)for q,t in zip(S,T)],'1e-54')
        nul([v-u for l,t in zip(L,TT)for v,u in zip(read(l),t)],'1e-52')
        nul([dot(q,[v-u for v,u in zip(read(l),t)])for q in VS for l,t in zip(extras,extt)],'1e-50')
        return C,bn,a0,nf,ne,gn,L,TT,VS
    order=[fresh[i]for i in ((1,2,0)if case=='A'else(0,1,2))];c,b,a,nf,ne,gn,L,TT,VS=arrange(order);check([p-q for p,q in zip(order,[cfg['e1'],cfg['al'],cfg['b']])],'1e-86')
    for j in range(14):check([dot(b,[u**j for u in c])-O/(j+1)],'1e-77')
    print('actual terminal beta scale and fifth normalized clock',d.str(14),w.str(14));print('five physical terminal rough clocks',*[v.str(12)for v in tail]);print('three actual compensators (two early, one late)',*[v.str(12)for v in order]);print('12x12 forward and 9x9 weighted reverse repair minors',nf.str(10),ne.str(10))
    # This original size-fourteen star-of-star defect is separated on the certified coefficient boxes.
    by6=[v*(t**6)for v,t in zip(b,c)];c6=[t**6 for t in c];defect=dot(by6,[dot(row,c6)for row in a])-O/98;nz(defect)
    print('original order-14 defect b^T C^6 A c^6 - 1/98',defect.str(13))
    j=rr[0];ell=(TT[2][j]/b[j]-(1-c[j])**3/3)/nz(gn[j]);nz(ell);print("physical marked row coefficient",ell.str(10))
    if orig:original(locals(),13)
    return locals()
if __name__=='__main__':actualbridge(True)
