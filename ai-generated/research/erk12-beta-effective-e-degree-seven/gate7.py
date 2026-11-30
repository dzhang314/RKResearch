"""Outward exact shifted-e degree-seven virtual-B6 starter gate."""
from pathlib import Path
import sys
p=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(p/'erk12-beta-off-reference-virtual-b6'))
from early import *
sys.path.insert(0,str(p/'erk12-beta-released-five-fourth-hole'))
from scalar import bracket,ibro
J6=list(map(QF,['1/429','-9/143','75/143','-25/13','45/13','-3','1']))
EB=bracket(J6,QF(60,100),QF(61,100),300)
def core(vals,C,deep=False):
    x,y,d0=vals;e=C(EB);h=[C(0),*map(C,J6)]
    Z4=nod([0,x,y,e]);s0=h[6]+x+y+e
    gs=[Z4,[0]+Z4,mul(Z4,[0,0,s0,1])]
    nom=lambda g:add(g,xy(h,-(g[7]if len(g)>7 else 0)))
    E=lambda g:ev(int0(nom(g)),e)
    def gauge(g):
        f=int0(nom(g))
        a,b=-ev(f,x)/ev(h,x),-ev(f,y)/ev(h,y)
        k=(b-a)/(y-x)
        return add(f,mul(h,[a-k*x,k]))
    gg=list(map(gauge,gs));ee=list(map(E,gs))
    U=mul(nod([0,0,e]),[21*e*e/180,-59*e/180,C(QF(36,180))])
    V=mul(nod([0,0,e]),[0,-2*e/90,C(QF(3,90))])
    L=add(xy(U,ev(deriv(V),x)),xy(V,-ev(deriv(U),x)))
    c0=ev(h,x)*ev(L,y)-ev(L,x)*ev(h,y)
    if not deep:return [c0,*[ee[0]*ev(gg[j],d0)-ee[j]*ev(gg[0],d0)for j in (1,2)]]
    r0=cross(ee,[1,d0,d0*d0*(d0+s0)])
    q=add(add(xy(gg[0],r0[0]),xy(gg[1],r0[1])),xy(gg[2],r0[2]))
    wr,v0=pdiv(q,mul(Z4,[-d0,1]))
    return dict(e=e,x=x,y=y,d0=d0,gauge=gauge,E=E,Z4=Z4,d1_poly=wr,rem=v0,H=h,
                J=list(map(C,J6)),Lx=ev(L,x),Ly=ev(deriv(L),y),Ex=ee[0],card=r0)

def actual(d,d1):
    x,y,e,d0,h,Z4,E,gauge=[d[k]for k in ('x','y','e','d0','H','Z4','E','gauge')]
    Z6=mul(Z4,nod([d0,d1]));zz=mul(Z6,[x+y+e+d0+d1+h[6],1])
    ec=E(zz)
    rows=[]
    for u in (e,d0,d1):
        k0,_=pdiv(Z6,[-u,1]);k0=xy(k0,1/ev(k0,u))
        g=add(k0,xy(zz,-E(k0)/ec))
        rows.append(gauge(g))
    return dict(**d,d1=d1,R=rows,Ez=ec,card1=dot(d['card'],[1,d1,d1*d1*(d1+h[6]+x+y+e)]))
def center():
    mp.mp.dps=107
    h=mp.findroot(lambda x,y,d:core([x,y,d],fq_m),
                  ('0.7488651068889928','0.4534034112377447','0.63641653732352'),tol=mp.mpf('1e-97'),maxsteps=35)
    for w in h:print(mp.nstr(w,95))
    q=core(h,fq_m,True)
    u=mp.findroot(lambda u:ev(q['d1_poly'],u),('.902','.905'))
    zz=actual(q,u)
    print('d1',mp.nstr(u,60))
    print([(k,mp.nstr(zz[k],25))for k in ('Lx','Ly','Ex','Ez','card1')],flush=True)
CENT=[
 '0.74886510688963986705268568624178479780839633820002778515612254928626597979098075047276198087857',
 '0.45340341123653905522634259678515050176000296019012231506680145984803137676184652963986953377958',
 '0.63641653732598200578861725705134357264943906166838940737883507975388367775849528075403537140497',
]
def verify():
    C=list(map(QF,CENT));rad=QF(1,2**145);B=[I(c-rad,c+rad)for c in C]
    jet=lambda v:core([AD(z,[int(i==j)for j in range(3)])for i,z in enumerate(v)],AD)
    f0,f1=jet(C),jet(B)
    mid=lambda v:(v.lo+v.hi)/2;mag=lambda v:max(abs(v.lo),abs(v.hi))
    M=[[mid(v)for v in f.g]for f in f0];r=det(M);assert r
    cc=list(zip(*M,strict=True))
    T=[xy(cross(cc[(i+1)%3],cc[(i+2)%3]),1/r)for i in range(3)]
    sh=max(mag(dot(u,[f.v for f in f0]))for u in T)
    ga=max(sum(mag(int(i==j)-sum(u*v.g[j]for u,v in zip(row,f1,strict=True)))for j in range(3))for i,row in enumerate(T))
    assert sh<rad/(2**100)and ga<QF(1,2**98)
    d=core(B,I.box,True)
    i=ibro(d['d1_poly'],QF(89,100),QF(91,100),140)
    assert ev(deriv(d['d1_poly']),i).sign()
    x=actual(d,i)
    assert all(x[k].sign()for k in ('Lx','Ly','Ex','Ez','card1'))
    pp=[I(0),I(1),*[x[k]for k in ('e','x','y','d0','d1')]]
    assert all((s-t).sign()for j,s in enumerate(pp)for t in pp[:j])
    assert all(ev(x['J'],x[k]).sign()for k in ('x','y','d0','d1'))
    assert all(t.lo<=0<=t.hi for t in d['rem'])
    for j,R in enumerate(x['R']):
        ys=[I(0),d['x'],d['y'],d['e'],*([d['d0']]if j>=1 else []),*([i]if j>=2 else [])]
        assert all((lambda u:u.lo<=0<=u.hi)(ev(R,z))for z in ys)
    print('Exact moved-e degree-seven joint root:',float(sh/rad),float(ga),flush=True)
    print('Guarded original clocks',[(k,x[k].show())for k in ('e','x','y','d0','d1')],flush=True)
    return x
if __name__=='__main__':
    if '--center'in sys.argv:center()
    else:verify()
