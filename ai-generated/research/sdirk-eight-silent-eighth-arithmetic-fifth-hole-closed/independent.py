"""Fresh-place, direct-physical interpolation of the five-peg system.
All finite parents built from values; no imported polynomial graph or cached
characteristic-zero eliminants. Reuses only direct arithmetic-tap utilities.
"""
import importlib.util,sys
from pathlib import Path
from hashlib import sha256
from flint import nmod_mpoly_ctx,nmod_poly
sys.dont_write_bytecode=True
path=Path(__file__).resolve().parents[1]/'sdirk-eight-silent-eighth-two-holes-arithmetic'/'independent.py'
spec=importlib.util.spec_from_file_location('twohole_taps',path)
m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
p=m.p;inv=m.inv;a0,b0=m.a,m.b;ha,hb=m.ha,m.hb
lp=m.poly(m.l4);l3=m.poly([-inv(20),3*inv(5),-3*inv(2),1])
X=m.poly([0,1]);sv=m.svals[:12];yv=tuple(range(26));gv=tuple(range(1,48))
ctx=nmod_mpoly_ctx.get(('g','s','y'),p)
def moment(P,j=0):return sum(int(v)*inv(i+j+1) for i,v in enumerate(P.coeffs()))%p
def det3(a,b,c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1])+a[1]*(b[2]*c[0]-b[0]*c[2])+a[2]*(b[0]*c[1]-b[1]*c[0]))%p
def det4(V):
    return sum((-1)**j*V[0][j]*det3(*[[r[i] for i in range(4) if i!=j] for r in V[1:]]) for j in range(3))%p

def grid():
    allg=[[],[],[],[]]
    for g in gv:
        a,b=g*a0%p,g*b0%p;x=(1-g)%p;c=(x-g*m.u)%p;k=m.k
        l=lambda s:int(lp((g*s)%p))
        L=m.line(a0,b0,l(a0)*inv(ha)%p,l(b0)*inv(hb)%p)
        alls=[[],[],[],[]]
        for s in sv:
            q=g*s%p;ys,e,h4,ra,rt,C,alpha=m.head(s)
            D=(l(s)-m.at(L,s)*h4)*inv(e)%p
            F=m.inter(ys,[(-D*v+ra*l(w))%p for w,v in zip(ys,alpha)])
            E=m.poly([1])
            sites=(a,b,q,c,x)
            for w in sites:E*=X-w
            es=[E]+[E//(X-w) for w in sites[:3]]
            mh=[[moment(v,i) for i in (2,1,0)] for v in es]
            K0=((b-X)*int(lp(a))*inv(ha)+(X-a)*int(lp(b))*inv(hb))
            d=(b-a)%p;scale=inv(g*e)
            r0=(d*int(lp(q))-h4*int(K0(q)))*scale%p
            out=[[],[],[],[]]
            for y in yv:
                z=g*y%p
                A,rem=divmod(int(lp(z))*l3-int(l3(z))*lp,X-z)
                assert not rem
                K1=(b-X)*int(A(a))*inv(ha)+(X-a)*int(A(b))*inv(hb)
                r1=(d*int(A(q))-h4*int(K1(q)))*scale%p
                U=A*r0-lp*r1;V=K1*r0-K0*r1
                T=(2*int(U(c))*int(V(x))-k*int(U(x))*int(V(c)))*inv(g)%p
                I=moment(U);Ur=int(U(z))
                assert (I*2800+r0)%p==0
                rows=[]
                for i,v in enumerate(es):
                    vals=[(Ur*mu-I*int(v(z))*pow(z,j,p))%p for j,mu in zip((2,1,0),mh[i])]
                    if i==0:rows.append(vals+[0])
                    else:
                        h=(ha,hb,h4)[i-1]
                        rows.append([h*w%p for w in vals]+[-int(V(sites[i-1]))%p])
                Z=det4(rows)*inv(pow(g,6,p)*e)%p
                for o,w in zip(out,(int(C(y)),int(F(y)),T,Z)):o.append(w)
            # One unused y sample validates each interpolated y section.
            for i,n in enumerate((4,4,6,24)):
                v=m.inter(yv[:n+1],out[i][:n+1])
                assert all(int(v(y))==w for y,w in zip(yv,out[i]))
                alls[i].append([int(v[j]) for j in range(n+1)])
        for i,(ns,ny) in enumerate(((3,4),(3,4),(4,6),(10,24))):
            terms=[]
            for j in range(ny+1):
                val=[r[j] for r in alls[i]]
                f=m.inter(sv[:ns+1],val[:ns+1])
                assert all(int(f(s))==v for s,v in zip(sv,val))
                terms.append([int(f[t]) for t in range(ns+1)])
            allg[i].append(terms)
    parents=[]
    for i,(ng,ns,ny) in enumerate(((0,3,4),(4,3,4),(20,4,6),(45,10,24))):
        co={}
        for j in range(ny+1):
            for t in range(ns+1):
                val=[a[j][t] for a in allg[i]]
                f=m.inter(gv[:ng+1],val[:ng+1])
                assert all(int(f(g))==v for g,v in zip(gv,val))
                for h,v in enumerate(f.coeffs()):co[h,t,j]=int(v)
        parents.append(ctx.from_dict(co))
    return parents


def uni(f):return nmod_poly([f.to_dict().get((i,0,0),0) for i in range(f.degrees()[0]+1)],p)

def main():
    C,F,T,Z=grid()
    g,s,y=ctx.gens();h=ctx.constant(0)
    for a in reversed(m.hcoef):h=h*s+a
    A,rem=divmod(C.resultant(F,2),h);assert not rem
    B=C.resultant(T,2);N=C.resultant(Z,2)
    assert [f.degrees() for f in (A,B,N)]==[(16,17,0),(80,34,0),(180,112,0)]
    d=uni(A.resultant(B,1));q=uni(A.resultant(N,1));f,rem=divmod(d,nmod_poly([0,1],p)**48)
    assert not rem and f[0] and (f.degree(),q.degree())==(1856,4852)
    H,a,b=f.xgcd(q);assert H==1 and f*a+q*b==1
    digest=sha256((';'.join(','.join(str(int(v)) for v in z.coeffs()) for z in (f,q,a,b))).encode()).hexdigest()
    print('independent direct-physical parents (1201,168,566); 47 x 12 x 26 samples; signed monic-quadratic row moments')
    print('degrees 1856,4852; leading',f.leading_coefficient(),q.leading_coefficient(),'Bezout digest',digest)
if __name__=='__main__':main()
