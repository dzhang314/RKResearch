"""Outward exact six-degree effective-e virtual B6 ingress."""
from pathlib import Path
import sys
p=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(p/'erk12-beta-off-reference-virtual-b6'))
from early import *

def core(vals,C,mores=False,dbranch=0):
    x,y,d0=vals
    h4=list(map(C,JP));e=C(QF(1,2));u=list(map(C,UP));v=list(map(C,VP))
    H=mul(nod([0,e]),h4)
    norm=lambda a:add(a,xy(H,-(a[6]if len(a)>6 else 0)))
    Ec=lambda a:ev(int0(norm(a)),e)
    def gauge(g):
        F=int0(norm(g))
        ox,oy=-ev(F,x)/ev(H,x),-ev(F,y)/ev(H,y)
        sl=(oy-ox)/(y-x)
        return add(F,mul(H,[ox-sl*x,sl]))
    Z4=nod([0,x,y,e]);gs=[[0]*j+Z4 for j in range(3)]
    M=list(map(Ec,gs));R=list(map(gauge,gs))
    L=add(xy(u,ev(deriv(v),x)),xy(v,-ev(deriv(u),x)))
    r0=ev(H,x)*ev(L,y)-ev(L,x)*ev(H,y)
    if not mores:return [r0,*[M[0]*ev(R[j],d0)-M[j]*ev(R[0],d0)for j in (1,2)]]
    vv=cross(M,[1,d0,d0*d0])
    N=add(add(xy(R[0],vv[0]),xy(R[1],vv[1])),xy(R[2],vv[2]))
    q,rat=pdiv(N,mul(Z4,[-d0,1]))
    dis=q[1]*q[1]-4*q[0]*q[2]
    sd=dis.sqrt()if isinstance(dis,I)else mp.sqrt(dis)
    roots=[(-q[1]+i*sd)/(2*q[2])for i in (-1,1)]
    d1=roots[dbranch]
    Z6=mul(Z4,nod([d0,d1]));eg=Ec(Z6)
    def cardinal(c):
        div,r=pdiv(Z6,[-c,1])
        f=xy(div,1/ev(div,c))
        return add(f,xy(Z6,-Ec(f)/eg))
    R2=[gauge(cardinal(c))for c in (e,d0,d1)]
    return dict(x=x,y=y,e=e,d0=d0,d1=d1,roots=roots,R=R2,J=h4,H=H,Eg=eg,
                Hx=ev(H,x),Hy=ev(H,y),Ly=ev(deriv(L),y),Lx=ev(L,x),Z=Z6,
                g1=ev(vv,d1),g0=M[0],rem=rat)

BRANCH=0
CEN=[
 '0.1564428837102000573971968863574838440708170568116260617414655648578212184893799428184478392471',
 '0.7765742467399511093451874757350458340515321153537207551589873742703310712357386781325081589631',
 '0.9628305376072000846803754740069249367413659176429529016147343382700347167846524948138432625396',
]
def center():
    mp.mp.dps=104
    c=list(map(mp.mpf,sys.argv[2:5]))
    rt=mp.findroot(lambda a,b,d:core([a,b,d],fq_m),c,tol=mp.mpf('1e-96'),maxsteps=25)
    print([mp.nstr(t,94)for t in rt],flush=True)
    z=core(rt,fq_m,True)
    print('Further physical d1 branches:',[mp.nstr(t,30)for t in z['roots']],flush=True)
    for j in (0,1):
        z=core(rt,fq_m,True,j)
        print('Guards',j,[(k,mp.nstr(z[k],18))for k in ('Eg','Hx','Hy','Ly','Lx','g1','g0')],flush=True)

def certified():
    c=list(map(QF,CEN));rad=QF(1,2**150);boxes=[I(z-rad,z+rad)for z in c]
    def jet(v):return core([AD(a,[int(i==j)for j in range(3)])for i,a in enumerate(v)],AD)
    fc,fb=jet(c),jet(boxes)
    mid=lambda a:(a.lo+a.hi)/2
    mag=lambda a:max(abs(a.lo),abs(a.hi))
    M=[[mid(v)for v in c.g]for c in fc]
    d=det(M);assert d
    cs=list(zip(*M,strict=True));T=[xy(cross(cs[(i+1)%3],cs[(i+2)%3]),1/d)for i in range(3)]
    sh=max(mag(dot(u,[a.v for a in fc]))for u in T)
    ga=max(sum(mag(int(i==j)-sum(a*b.g[j]for a,b in zip(u,fb,strict=True)))for j in range(3))for i,u in enumerate(T))
    assert sh<rad/(2**107) and ga<QF(1,2**105)
    z=core(boxes,I.box,True,BRANCH)
    assert all(z[k].sign()for k in ('Eg','Hx','Hy','Ly','Lx','g1','g0'))
    v=[I(0),I(1),z['e'],z['x'],z['y'],z['d0'],z['d1']]
    assert all((a-b).sign()for i,a in enumerate(v)for b in v[:i])
    assert all(ev(z['J'],w).sign()for w in v)
    is0=lambda a:a.lo<=0<=a.hi
    assert all(is0(r)for r in z['rem'])
    for j,g in enumerate(z['R']):
        where=[I(0),z['x'],z['y'],z['e'],*([z['d0']]if j>=1 else []),*([z['d1']]if j==2 else [])]
        assert all(is0(ev(g,w))for w in where)
    print('No-hole exact contraction displacement/radius and gain',float(sh/rad),float(ga),flush=True)
    print('Guarded exact effective-e early clocks',[(k,z[k].show())for k in ('x','y','e','d0','d1')],flush=True)
    return z

if __name__=='__main__':
    if '--center'in sys.argv:center()
    else:certified()
