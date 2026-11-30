"""Exact outward real common-root construction for the virtual B6 ingress."""
from pathlib import Path
import sys
p=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(p/'erk12-beta-released-five-parallel-three-adjoints'))
from certify import I,AD,mp,QF,ev,add,mul,xy,nod,dot,cross,det,deriv,fq_m
sys.path.insert(0,str(p/'erk12-beta-released-five-fourth-hole'))
from hole import U,V,J,co
JP=list(map(lambda v:QF(str(v)),co(J)))
UP=list(map(lambda v:QF(str(v)),co(U)))
VP=list(map(lambda v:QF(str(v)),co(V)))
E=[QF(k)for k in ['-413/132','-7/11','-17/132','-3/176','1/176','1/132']]
H=[QF(0)]+JP
AA=[(QF(1,2)**j-E[j])/ev(H,QF(1,2))for j in range(6)]
def fn(a,b):
    return sum(a*b for a,b in zip(a,b))
def int0(a):return [0]+[v/(i+1)for i,v in enumerate(a)]
def pdiv(a,b):
    a=list(a);q=[0]*(len(a)-len(b)+1)
    for k in range(len(q)-1,-1,-1):
        v=a[k+len(b)-1];q[k]=v
        for j,c in enumerate(b):a[k+j]-=v*c
    return q,a[:len(b)-1]
def construction(vals,C,deep=False):
    x,y,b=vals
    j=list(map(C,JP));h=[0]+j;u=list(map(C,UP));v=list(map(C,VP))
    e=list(map(C,E)); al=list(map(C,AA))
    z=nod([0,x,y])
    g=[[0]*k+z for k in range(3)];E0=[fn(e,f)for f in g]
    def gauge(a):
        f=int0(add(a,xy(h,-fn(al,a))))
        a0=-ev(f,x)/(x*ev(j,x));a1=-ev(f,y)/(y*ev(j,y));t=(a1-a0)/(y-x)
        return add(f,mul(j,[0,a0-t*x,t]))
    R=[gauge(a)for a in g]
    L=add(xy(u,ev(deriv(v),x)),xy(v,-ev(deriv(u),x)))
    come=ev(h,x)*ev(L,y)-ev(L,x)*ev(h,y)
    if not deep:
        f=[E0[0]*ev(R[k],b)-E0[k]*ev(R[0],b)for k in (1,2)]
        return [come,*f]
    vec=cross(E0,[1,b,b*b])
    Q=add(add(xy(R[0],vec[0]),xy(R[1],vec[1])),xy(R[2],vec[2]))
    ro,rem0=pdiv(Q,mul(z,[-b,1]))
    rr=(ro[1]*ro[1]-4*ro[2]*ro[0])
    sd=rr.sqrt()if isinstance(rr,I)else mp.sqrt(rr)
    d1s=[(-ro[1]+sgn*sd)/(2*ro[2])for sgn in (-1,1)]
    md=lambda u:(u.lo+u.hi)/2 if isinstance(u,I) else u
    d1=min(d1s,key=lambda z:abs(float(md(z))-.57)) # disjoint explicit guards below
    zp=mul(z,nod([b,d1]));ez=fn(e,zp)
    ge=xy(zp,1/ez)
    def cq(d,other):
        dg=mul(z,[-other,1])
        ca=xy(dg,1/ev(dg,d))
        return add(ca,xy(zp,-fn(e,ca)/ez))
    gd0=cq(b,d1);gd1=cq(d1,b)
    re,rb,rd=map(gauge,(ge,gd0,gd1))
    return dict(x=x,y=y,d0=b,d1=d1,roots=d1s,Zp=zp,ez=ez,j=j,h=h,R=[re,rb,rd],Jx=ev(j,x),Jy=ev(j,y),Lx=ev(L,x),
                Ly1=ev(deriv(L),y),common=come,nonzero=ev(vec,d1),rem=rem0,eqcoeff=E0[0])

CENT=[
 '0.454227935409526214519113642873521078231274974678587719394113495498195667649934571830500874',
 '0.190676888209460045325788240586184583811878770790444262977991388029337057648173613362544314',
 '0.137029919440908551978880559498437177983439637906992235874478923811359936648819526513946445',
]
def center():
    mp.mp.dps=100
    q=mp.findroot(lambda x,y,b:construction([x,y,b],fq_m),('.4542279354095332','.19067688820935128','.13702991944105988'),
        tol=mp.mpf('1e-90'),maxsteps=30)
    for a in q:print(mp.nstr(a,90))
    zz=construction(q,fq_m,True)
    print('d1 choices',zz['roots'])
    print('actual ingress guards',[(k,mp.nstr(zz[k],20))for k in ('ez','Jx','Jy','Lx','Ly1','nonzero','eqcoeff')])

def certify():
    vv=list(map(QF,CENT));rad=QF(1,2**155);cube=[I(v-rad,v+rad)for v in vv]
    f=lambda v:construction([AD(w,[int(i==j)for j in range(3)])for i,w in enumerate(v)],AD)
    mid=lambda r:(r.lo+r.hi)/2
    mag=lambda r:max(abs(r.lo),abs(r.hi))
    f0,fp=f(vv),f(cube)
    a=[[mid(w)for w in u.g]for u in f0]
    du=det(a);assert du
    t=list(zip(*a,strict=True));ii=[xy(cross(t[(i+1)%3],t[(i+2)%3]),1/du)for i in range(3)]
    shift=max(mag(dot(r,[v.v for v in f0]))for r in ii)
    gain=max(sum(mag(int(i==j)-sum(a*b.g[j]for a,b in zip(row,fp,strict=True)))for j in range(3))
        for i,row in enumerate(ii))
    assert shift<rad/(2**113) and gain<QF(1,2**113)
    print('Exact three-gate contraction:',float(shift/rad),float(gain),flush=True)
    d=construction(cube,I.box,True)
    assert QF(56,100)<d['d1'].lo<=d['d1'].hi<QF(58,100)
    assert all(d[k].sign()for k in ('ez','Jx','Jy','Lx','Ly1','nonzero','eqcoeff'))
    q=lambda a: a.lo<=0<=a.hi
    assert all(q(r)for r in d['rem'])
    cer=[I(0),I(QF(1,2)),I(1),d['x'],d['y'],d['d0'],d['d1']]
    assert all((a-b).sign()for i,a in enumerate(cer)for b in cer[:i])
    assert all(ev(d['j'],v).sign()for v in cer)
    R0,R1,R2=d['R']
    for i,R in enumerate((R0,R1,R2)):
        assert all(q(ev(R,v))for v in [I(0),d['x'],d['y'],*([d['d0']]if i>=1 else []),*([d['d1']]if i>=2 else [])])
    print('Guarded real early clocks:',[(k,d[k].show())for k in ('x','y','d0','d1')],flush=True)
    return d
if __name__=='__main__':
    if '--center'in sys.argv:center()
    else:certify()
