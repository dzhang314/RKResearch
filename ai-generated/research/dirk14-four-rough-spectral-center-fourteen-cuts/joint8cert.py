from pathlib import Path
import sys,hashlib
d=Path(__file__).resolve().parents[1]/'dirk14-six-measured-eight-central-cuts-real-order-twelve'
assert hashlib.sha256((d/'SHA256SUMS').read_bytes()).hexdigest()=='aaaf9904fff56ba3ca5386d297dc31cbcdd1d50dfa4a50e5db8173d4ebda9618'
for ln in (d/'SHA256SUMS').read_text().splitlines():
    dg,f=ln.split();assert hashlib.sha256((d/f).read_bytes()).hexdigest()==dg
sys.path.insert(0,str(d))
from systemone import *
def calc8(z0,z1,z2,z3,d0,d1,d2,v,detail=False):
    ty=type(z0);zero=ty(0);one=ty(1);s=one*4/7;z=[z0,z1,z2,z3];D=[d0,d1,d2,one];pc=hull(z)
    F=mul(pc,mul([zero,one,-one],[-s,one]));mo=[integral([zero]*j+F,one)for j in range(7)]
    M3=solve([mo[i:i+3]for i in (0,1,2)],[-mo[i+3]for i in (0,1,2)])+[one];G0=dot(mo[3:7],M3)
    m1,m2,m3=rootsin(M3,[('.80','.81'),('.93','.95'),('.25','.27')]);nodes=[zero,s,m1,m2,m3,one,*z];W=[]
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
def center8():
    seeds=['.057040167','.163478415','.41551640','.63162739','.18186966','.87202099','.77667566','.054116087']
    bx,jd,rho,off=contraction(regular,seeds,8,radius='1e-152');nz(jd);g=calc8(*bx,detail=True);z=g['z'];v=bx[-1];assert 0<v<z[0]and all(w>0 for w in g['W'])
    N1=g['N1'];E=g['E'];H=g['Ms1'];dr=g['pd']
    def rec(pi):
        lif=[E(pi,H,hull(z[:j]+z[j+1:]))/(n*d)for j,(n,d)in enumerate(zip(N1,dr))]
        co=inter(z,lif);check([co[3]],'1e-90');return co[:3]
    A0,A1=rec(g['pi11']),rec(g['xp11']);F=add(A1,[Z]+A0,-1);nz(F[3]);check(g['ee'],'1e-119');nz(pp(g['S12'],g['m3']));nz(g['A0']**2+g['A1']**2)
    print('eight independent branch equations, Jacobian',jd.str(12),'strict derivative norm',rho.str(5))
    print('four virtual clocks, three virtual ratios, first late rough',*[q.str(13)for q in bx])
    print('measured clocks',*[g[k].str(11)for k in ('s','m1','m2','m3')],'positive scalar mass floor',min(g['W']).str(10))
    ev=g['e'];pi=g['pi14'];m1=(g['se'][0]/nz((v-z[0])*ev[0]));nz(O+m1);K=pri(pi);Kv=add([pp(K,O)],K,-1);vp=mul([v,-O],pi);pure=g['pure'];delta=(Kv[-1]-m1*vp[-1])/nz(pure[-1]);check(add(add(Kv,vp,-m1),pure,-delta),'1e-95');check(g['out'],'1e-95');print('exact spectral subset, k and d',m1.str(13),delta.str(10))
    print('early-rough cubic coefficients',*[v.str(11)for v in F])
    return g,F
if __name__=='__main__':center8()
