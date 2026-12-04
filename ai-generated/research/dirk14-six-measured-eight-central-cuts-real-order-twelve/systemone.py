from baseone import *
from math import comb
rt0=[(5+A(5).sqrt())/10,(5-A(5).sqrt())/10,O]
f0=[(1+A(5).sqrt())/1800,(1-A(5).sqrt())/1800,-O/180]
Bp=inter(rt0,f0);Gb=hull(rt0)
def xi(p,x):return pp(p,x)
def integral(p,one):return pp(pri(p),one)
def rootsin(p,br):
    vals=[t.v if isinstance(t,J) else t for t in p];pc=P(vals);out=[]
    for a,b in br:
        r=rt(pc,a,b,700);dr=nz(pc.derivative()(r))
        if isinstance(p[0],J):out.append(J(r,[-pp([t.d[k] if isinstance(t,J) else Z for t in p],r)/dr for k in range(J.n)]))
        else:out.append(r)
    return out
def calc(a,b,s,d0,d1,d2,detail=False):
    ty=type(a);zero=ty(0);one=ty(1);D=[d0,d1,d2,one];pnormalized=add(Bp,mul(Gb,[b,a]));p=[q/s**j for j,q in enumerate(pnormalized)];z=rootsin(p,[('.053','.064'),('.16','.168'),('.418','.43'),('.585','.596')]);F=mul(p,mul([zero,one,-one],[-s,one]));mo=[integral([zero]*j+F,one)for j in range(7)];M3=solve([mo[i:i+3]for i in (0,1,2)],[-mo[i+3]for i in (0,1,2)])+[one];G0=dot(mo[3:7],M3);m1,m2,m3=rootsin(M3,[('.791','.803'),('.93','.944'),('.251','.264')]);nodes=[zero,s,m1,m2,m3,one,*z];HH=hull(nodes);W=[]
    for j,t in enumerate(nodes):
        co=hull(nodes[:j]+nodes[j+1:]);W.append(integral(co,one)/pp(co,t))
    w=W[6:];pc=hull(z);pd=[pp(hull(z[:j]+z[j+1:]),q)for j,q in enumerate(z)];mons=[hull(vals)for vals in ([zero,s,m1],[zero,s,m1,m2],[zero,s,m1,m2,m3])];Ms1,Ms2,Ms3=mons
    def psi(anch,vals):
        H=hull(anch);return mul(H,inter(z,[v/pp(H,x)for x,v in zip(z,vals)]))
    pi11=psi([one,m2,m3],D);xp11=psi([one,m2,m3],[t*d for t,d in zip(z,D)]);pi12=psi([one,m3],D);pi13=psi([one],D);pure=mul([one,-one],pc);N1,N2,N3=[[ww*pp(H,t)*dv for ww,t,dv in zip(w,z,D)]for H in mons];li1=[1/(n*dr)for n,dr in zip(N1,pd)];li2=[1/(n*dr)for n,dr in zip(N2,pd)];hh=[1/(n*dr*dr)for n,dr in zip(N3,pd)];A0=sum(hh,zero);A1=dot(hh,z);li3=[(A0*t-A1)/(n*dr)for t,n,dr in zip(z,N3,pd)];S11=inter(z,li1);S12=inter(z,li2);S13=inter(z,li3)[:3]
    # S13's cubic coefficient vanishes identically by its cardinal definition.
    def E(pi,H,S):return integral(mul(pi,pri(mul(H,S))),one)
    out=[G0,E(pi11,Ms1,S11),E(xp11,Ms1,S11),E(pi12,Ms2,S12),E(pi13,Ms3,S13),E(pure,Ms3,S13)]
    return locals() if detail else out
def center():
    seeds=['.89688836670','-.15825767896','.56832668192','1.25653078','3.17210148','1.20810799']
    bx,jd,rho,off=contraction(calc,seeds,6,radius='1e-172');g=calc(*bx,True);nz(jd);print('original six residuals Jacobian',jd.str(10),'contraction row norm',rho.str(5));print('a,b,s and three projective values',*[q.str(12)for q in bx])
    return bx,g
if __name__=='__main__':center()
