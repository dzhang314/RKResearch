from pins import pin,sys
d=pin('dirk14-six-measured-eight-central-cuts-real-order-twelve')
sys.path.insert(0,str(d))
from systemone import *
def calc8(z0,z1,z2,z3,d0,d1,d2,v,s,detail=False):
    ty=type(z0);zero=ty(0);one=ty(1);z=[z0,z1,z2,z3];D=[d0,d1,d2,one];pc=hull(z)
    F=mul(pc,mul([zero,one,-one],[-s,one]));mo=[integral([zero]*j+F,one)for j in range(7)]
    M3=solve([mo[i:i+3]for i in (0,1,2)],[-mo[i+3]for i in (0,1,2)])+[one];G0=dot(mo[3:7],M3)
    m1,m2,m3=rootsin(M3,[('.78','.83'),('.925','.955'),('.22','.315')]);nodes=[zero,s,m1,m2,m3,one,*z];W=[]
    for j,t in enumerate(nodes):
        co=hull(nodes[:j]+nodes[j+1:]);W.append(integral(co,one)/pp(co,t))
    w=W[6:];pd=[pp(hull(z[:j]+z[j+1:]),q)for j,q in enumerate(z)];mons=[hull(vals)for vals in ([zero,s,m1],[zero,s,m1,m2],[zero,s,m1,m2,m3])];Ms1,Ms2,Ms3=mons
    def psi(anch,vals):
        H=hull(anch);return mul(H,inter(z,[q/pp(H,x)for x,q in zip(z,vals)]))
    pi11=psi([one,m2,m3],D);xp11=psi([one,m2,m3],[t*d for t,d in zip(z,D)]);pi12=psi([one,m3],D);pi13=psi([one],D);pure=mul([one,-one],pc)
    N1,N2,N3=[[ww*pp(H,t)*dv for ww,t,dv in zip(w,z,D)]for H in mons];li1=[1/(n*dr)for n,dr in zip(N1,pd)];li2=[1/(n*dr)for n,dr in zip(N2,pd)]
    hh=[1/(n*dr*dr)for n,dr in zip(N3,pd)];A0=sum(hh,zero);A1=dot(hh,z);li3=[(A0*t-A1)/(n*dr)for t,n,dr in zip(z,N3,pd)];S11=inter(z,li1);S12=inter(z,li2);S13=inter(z,li3)[:3]
    def E(pi,H,S):return integral(mul(pi,pri(mul(H,S))),one)
    e=[dv*pp(hull(z[:i]+z[i+1:]),v)for i,dv in enumerate(D)];pi14=psi([one],e);K=pri(pi14);se=[pp(K,one)-pp(K,t)for t in z];r0,r3=se[0],se[3];b0,b3=e[0],e[3]
    ee=[(z3-z0)*(se[i]*b0-r0*e[i])*b3-(z[i]-z0)*(r3*b0-r0*b3)*e[i]for i in (1,2)]
    out=[G0,E(pi11,Ms1,S11),E(xp11,Ms1,S11),E(pi12,Ms2,S12),E(pi13,Ms3,S13),E(pure,Ms3,S13),*ee]
    return locals()if detail else out
def regular(*args):
    g=calc8(*args,detail=True);T=g['se'];D=g['D'];return g['out'][:4]+[g['out'][5]]+[T[i]-D[i]*T[3]for i in range(3)]
def diag9(*args):
    g=calc8(*args,detail=True);T=g['se'];D=g['D'];vp=pri([g['zero']]+g['pc']);gate=pp(vp,g['s'])
    return g['out'][:4]+[g['out'][5]]+[T[i]-D[i]*T[3]for i in range(3)]+[gate]
def get9():
    seeds=['.058995496','.17586965','.43206195','.59389683','.39201257','.98869158','.90860808','.054198238','.579567631']
    bx,jd,r,off=contraction(diag9,seeds,9,radius='1e-148');nz(jd);g=calc8(*bx,detail=True);check(g['out']+diag9(*bx),'1e-88');assert 0<g['v']<bx[0];print('certified zero-diagonal spectral point',g['s'].str(15),'raw Jacobian',jd.str(12),'contraction',r.str(7))
    return g,None
if __name__=='__main__':get9()
