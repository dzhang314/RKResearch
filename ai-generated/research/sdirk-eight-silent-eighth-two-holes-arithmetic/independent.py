"""Independent finite replay, p=1201. No fifth-graph or resultant-poly modules.
Uses nmod_poly for field polynomials and direct-physical stage equations."""
from flint import nmod_poly
from functools import lru_cache
from hashlib import sha256

p=1201;t=168;u=566;iv=[0]+[pow(i,-1,p) for i in range(1,p)]
def inv(c):return iv[c%p]
a=(2+2*t)%p;b=(3+4*t)%p;m=(1+6*t)*inv(2)%p
ha=(a-1)*inv(2)%p;hb=(b-1-m)*inv(2)%p
k=(1+2*u-u*u)%p
def line(x,y,c,d):
    v=(d-c)*inv(y-x)%p
    return ((c-v*x)%p,v)
def at(L,z):
    r=0
    for a in reversed(L):r=(r*z+a)%p
    return r
def poly(L):return nmod_poly([i%p for i in L],p)
def mull(A,B):return [int(c) for c in (poly(A)*poly(B)).coeffs()]
def Syl(a,b,n,m):
    # Determinants defined at their fixed bidegrees, including simultaneous leading losses.
    d=a.degree();e=b.degree()
    if d<0 or e<0 or (d<n and e<m):return 0
    h=int(a.resultant(b))
    if d<n:h=h*pow(-int(b[e]) if m%2 else int(b[e]),n-d,p)%p
    if e<m:h=h*pow(int(a[d]),m-e,p)%p
    return h

@lru_cache(None)
def iph(xs):
    xs=list(xs)
    m=[]
    for i,z in enumerate(xs):
        f=poly([1])
        for j,x in enumerate(xs):
            if i!=j:f*=poly([-x,1])
        m.append(f*inv(int(f(z))))
    return m
def inter(xs,ys):
    base=iph(tuple(xs))
    return sum((y*f for y,f in zip(ys,base)),poly([]))
def goffs(xs,ys):
    # Equispaced Newton heads; thresholds are bigger than deg even for 1184.
    yy=[int(k) for k in ys];s=poly([]);b=poly([1]);j=0
    while yy:
        s+=b*yy[0];yy=[(t-y)%p for t,y in zip(yy[1:],yy[:-1])]
        b*=poly([-xs[j],1])*inv(j+1);j+=1
    return s
pq=lambda Y,h:[(Y-1-2*h)%p,(Y*Y*inv(2)-Y-2*h)%p,(Y**3*inv(3)-Y**2-4*h*inv(3))%p]
hcoef=[v*inv(-4*inv(3)+2*(a+b)-2*a*b)%p for v in (a*b,-a-b-a*b,1+(a+b)*inv(2),-inv(3))]
l4=[inv(70),-2*inv(7),9*inv(7),-2,1]
LA=line(a,b,1,(hb+m*ha)*inv(hb))
LT=line(a,b,(a**3+a-1-a**4*inv(4))*inv(ha),(b**3+b-1-m+m*a**3-b**4*inv(4))*inv(hb))
# s samples avoid actual divided head differences; 21 points determine the true y-resultant.
svals=tuple(i for i in range(26) if i not in (a,b))[:21]
@lru_cache(None)
def head(s):
    yv=tuple(i for i in range(10) if i not in (a,b,s))[:5]
    h4=at(hcoef,s);p0,p1,p2=pq(s,h4)
    al=(b*p0-p1)*inv(b-a)%p;be=(p0-al)%p
    assert (al*a*a+be*b*b-p2)%p==0
    e=(s-a)*(s-b)%p
    ra=(h4+al*ha+be*hb-at(LA,s)*h4)*inv(e)%p
    rt=(s**3-s**4*inv(4)+2*h4+al*a**3+be*b**3-at(LT,s)*h4)*inv(e)%p
    # These are the two calibrated actual fifth reads at h5=0.
    F=[]
    for y in yv:
        moments=pq(y,0)
        taps=[]
        for A,B,C in ((a,b,s),(b,s,a),(s,a,b)):
            taps.append((moments[2]-(B+C)*moments[1]+B*C*moments[0])*inv((A-B)*(A-C))%p)
        A0=(taps[0]*ha+taps[1]*hb+taps[2]*h4)%p
        B0=(y**3-y**4*inv(4)+sum(v*w**3 for v,w in zip(taps,(a,b,s))))%p
        F.append(((rt*A0-ra*B0)%p,A0))
    return yv,e,h4,ra,rt,inter(yv,[z[0] for z in F]),[z[1] for z in F]

def sample(g):
    x=1-g;c=x-g*u
    l=lambda z:at(l4,g*z%p)
    LL=line(a,b,l(a)*inv(ha)%p,l(b)*inv(hb)%p)
    H0=[h*pow(g,3-j,p)%p for j,h in enumerate(hcoef)]
    B=2*at(H0,c)-k*at(H0,x)
    A1=[];A2=[];H=[];LP=[];LR=[]
    def physical_calibration(z):
        hv=at(hcoef,z);p0,p1,p2=pq(z,hv)
        al=(b*p0-p1)*inv(b-a)%p;be=(p0-al)%p;den=inv((z-a)*(z-b))
        return ((hv+al*ha+be*hb-at(LA,z)*hv)*den%p,
                (z**3-z**4*inv(4)+2*hv+al*a**3+be*b**3-at(LT,z)*hv)*den%p,
                (l(z)-at(LL,z)*hv)*den%p)
    for s in svals:
        ys,e,h4,ra,rt,C,delta0=head(s)
        D=(l(s)-at(LL,s)*h4)*inv(e)%p
        FA=inter(ys,[(-D*z+ra*l(y))%p for y,z in zip(ys,delta0)])
        A1.append(Syl(C,FA,4,4))
        es=mull(mull([-g*a,1],[-g*b,1]),[-g*s,1])
        A=(2*at(es,c)-k*at(es,x))%p
        if len(LP)<8:
            # Recover the actual fifth's two slopes from the degree-0,1,2 predecessor moments.
            hp=((-2)%p,(-2)%p,(-4*inv(3))%p)
            ts=[(hp[2]-(B+C)*hp[1]+B*C*hp[0])*inv((A-B)*(A-C))%p
                for A,B,C in ((a,b,s),(b,s,a),(s,a,b))]
            qa=[];rr=[]
            for y in ys:
                rap,rtp,dp=physical_calibration(y)
                um=(1-at(LA,y)+sum(v*w for v,w in zip(ts,(ha,hb,h4))))%p
                ut=(2-at(LT,y)+sum(v*w**3 for v,w in zip(ts,(a,b,s))))%p
                j=(rt*um-ra*ut)%p
                lam=(int(C(y))+j*at(hcoef,y))*inv((y-a)*(y-b)*(y-s))%p
                ra1=(D*rap-ra*dp)*inv(y-s)%p
                rt1=(D*rtp-rt*dp)*inv(y-s)%p
                dd=(rt*rap-ra*rtp)*inv(y-s)%p
                qa.append((ra1*ut-rt1*um+at(LL,y)*dd)%p)
                rr.append((j*B-lam*A)%p)
            uv=inter(ys[:3],qa[:3]);rv=inter(ys[:2],rr[:2])
            assert all(int(uv(y))==v and int(rv(y))==r for y,v,r in zip(ys,qa,rr))
            n=(k*at(es,c)*c+2*at(es,x)*x)%p;v=g*(k*at(es,c)+2*at(es,x))%p
            LP.append((int(uv[0])*v*v+int(uv[1])*n*v+int(uv[2])*n*n)%p)
            LR.append((int(rv[0])*v+int(rv[1])*n)%p)
        h=[(A*z-B*v)*inv(g)%p for z,v in zip(H0,es)]
        mo=[sum(v*inv(1+i+j) for i,v in enumerate(h))%p for j in range(5)]
        def shift(y):
            n0,n1,n2=[(mo[i+1]-g*y*mo[i])%p for i in range(3)]
            return (n0*n2-n1**2)%p
        v=inter(ys[:3],[shift(y) for y in ys[:3]])
        if s==svals[0]: assert all(shift(y)==int(v(y)) for y in ys)
        A2.append(Syl(C,v,4,2))
        z=mo;H.append((z[0]*(z[2]*z[4]-z[3]**2)-z[1]*(z[1]*z[4]-z[2]*z[3])+z[2]*(z[1]*z[3]-z[2]**2))%p)
    pp=inter(svals,A1);qq=inter(svals[:15],A2[:15]);mm=inter(svals[:4],H[:4])
    assert all(int(qq(s))==v and int(mm(s))==h for s,v,h in zip(svals,A2,H))
    sp=inter(svals[:5],LP[:5]);sr=inter(svals[:5],LR[:5])
    assert all(int(sp(s))==x and int(sr(s))==y for s,x,y in zip(svals,LP,LR))
    return Syl(sp,sr,4,4)*pow(g,-12,p)%p,Syl(sp,mm,4,3),Syl(pp,mm,20,3),Syl(pp,qq,20,14)

def main():
    assert (2*t*t-1)%p==(u**3-4*u*u-u+2)%p==0 and all(p%i for i in range(2,35))
    xs=list(range(1,1191)); rows=[sample(g) for g in xs]
    for off,deg in ((0,(64,96)),(2,(348,1184))):
        m,n=deg
        f=goffs(xs[:m+1],[r[off] for r in rows[:m+1]])
        q=goffs(xs[:n+1],[r[off+1] for r in rows[:n+1]])
        assert all((int(f(g)),int(q(g)))==r[off:off+2] for g,r in zip(xs,rows))
        h,A,B=f.xgcd(q)
        assert (f.degree(),q.degree())==deg and h==1 and f*A+q*B==1
        print('independent',('actual fifth hole' if off else 'nonhole fifth'),'p=1201,t=168,u=566; 1190 diagonal samples; genuine three-tap reads')
        print('degrees',f.degree(),q.degree(),'leading',f.leading_coefficient(),q.leading_coefficient(),'Bezout degrees',A.degree(),B.degree())
        print('digest',sha256((';'.join(','.join(str(int(v)) for v in z.coeffs()) for z in (f,q,A,B))).encode()).hexdigest())
if __name__=='__main__':main()
