"""Prototype original low rows with quadratic P,Q, and live third mark."""
from hashlib import sha256
from importlib.util import module_from_spec,spec_from_file_location
from pathlib import Path
from types import SimpleNamespace
import sys

R=Path(__file__).resolve().parents[1]
p=R/"dirk14-null-restore-fifth-delay-moving-scalar"
m=p/"SHA256SUMS"
assert sha256(m.read_bytes()).hexdigest()=="a466cbc8d24f4159d506ccc635ef81df2b3f0c864c5d77a515940c9b7ad05e79"
for l in m.read_text().splitlines():
    h,f=l.split(maxsplit=1)
    assert sha256((p/f).read_bytes()).hexdigest()==h
s=spec_from_file_location("literal_features",p/"circuit.py")
c=module_from_spec(s);s.loader.exec_module(c)
c.chart.DIM=4
D,P,X,Z,I,B,Mx,ctx=[getattr(c,k)for k in ("D","P","X","Z","I","B","Mx","ctx")]
dp,fit,hull,guard,rat,lins,J,sq,quad=[getattr(c,k)for k in ("dp","fit","hull","guard","rat","lins","J","sq","quad")]
d=lambda q:D(B(str(q)))
powv=lambda xs,j:[t**j for t in xs]

def head(r,u,z,hz,v,sign):
    for y in (r,u,z,v):
        guard(y);guard(y-I)
    # Only the original first two proper clocks and heights are retained.
    hr=r**3/(36*(r-1))
    hu=-u**3*(2*r-u)/(36*(r-1)*(r-2*u))
    for h in (hr,hu,hz):guard(h)
    la=3*(r-1)*(r-2)
    Y=[Z,I,r,u,z]; h=[Z,Z,hr,hu,hz]; G=[Z,rat(1,6),Z,Z,Z]
    rows=[[Z],[rat(1,2),rat(1,2)],
          c.pure(Y[:3],[r,r*r/2,r**3/3]),
          c.pure(Y[:4],[u,u*u/2,u**3/3,u**4/4+la*hu])]
    rows.append(lins([powv(Y,j)for j in range(4)]+[G],
          [z,z*z/2,z**3/3,z**4/4+la*hz,hz]))
    mp=lambda k,hh:dp(rows[k],[x**hh*p for x,p in zip(Y,h)])/h[k]
    P0=fit(Y[2:5],[(dp(rows[k],powv(Y,4))-Y[k]**5/5)/h[k]for k in range(2,5)])
    Q=fit(Y[2:5],[mp(k,0)for k in range(2,5)])
    guard(P0[2]);guard(Q[2])
    Y.append(v);G.append(Z)
    D0=[powv(Y,j)for j in range(5)]+[G]
    def av(hh):return lins(D0,[v,v*v/2,v**3/3,v**4/4+la*hh,v**5/5+P0(v)*hh,hh])
    hv=sq(*quad(lambda q:dp(av(q),h+[q])-q*Q(v)),sign)
    guard(hv)
    rows.append(av(hv));h.append(hv)
    inds=range(2,6)
    Y5=powv(Y,5)
    C=fit(Y[2:],[(dp(rows[k],Y5)-Y[k]**6/6)/h[k]for k in inds])
    R=fit(Y[2:],[mp(k,1)for k in inds])
    S=fit(Y[2:],[mp(k,2)for k in inds])
    T=lambda f:la*f[3]+P0*f[4]+C*f[5]
    E=lambda f:6*((f(Z)+f(I))/2-J(f)(I))
    def tar(y,g,h):
        return [y**(j+1)/(j+1)+g*E(X**j)+h*T(X**j)(y)for j in range(6)]+[
                g/2+h,Q(y)*h,R(y)*h,S(y)*h]
    F=[powv(Y,j)for j in range(6)]+[G,h,[a*b for a,b in zip(Y,h)],[a*a*b for a,b in zip(Y,h)]]
    assert all(0 in (dp(row,f)-u).v for y,g,t,row in zip(Y,G,h,rows)for f,u in zip(F,tar(y,g,t)))
    return SimpleNamespace(Y=Y,G=G,h=h,A=rows,P=P0,Q=Q,C=C,R=R,S=S,T=T,E=E,tar=tar)

def extension(r,u,z,hz,v,w,hw,sign):
    K=head(r,u,z,hz,v,sign)
    Y,G,H=K.Y+[w],K.G+[Z],K.h+[hw]
    a7=lins([powv(Y,j)for j in range(6)]+[G],K.tar(w,Z,hw)[:7])
    inp=lambda j:[y**j*h for y,h in zip(Y,H)]
    F=[dp(a7,inp(j))-hw*f(w)for j,f in enumerate((K.Q,K.R,K.S))]
    p=fit([Z,*Y[2:]],[Z,*H[2:]])
    B0=Y+[I]
    H7=hull([Z,I,*Y[2:]])
    q6=(X-1)*p
    A2=(X*q6).quo(H7)
    R2=X*q6-H7*A2
    rr=(R2-q6*(R2[6]/q6[6])).cut(5)
    ratio=R2[6]/q6[6]
    g2=-rat(1,6)
    # The two true marked differences after using (Y-1)h, first solve linear.
    gam=K.S(I)-K.R(I)-ratio*(K.R(I)-K.Q(I))-K.T(rr)(I)
    hd=(J(rr)(I)+g2*K.E(rr))/gam
    guard(hd)
    tl=K.tar(I,g2,hd)
    qlo=q6-q6[6]*X**6
    b6=(hd*(K.R(I)-K.Q(I))-J(qlo)(I)-g2*K.E(qlo)-hd*K.T(qlo)(I))/q6[6]
    Gi=G+[g2];hv=H+[hd]
    a8=lins([powv(B0,j)for j in range(7)]+[Gi],tl[:6]+[b6,tl[6]])
    F.append(dp(a8,hv)-hd*K.Q(I))
    K.F=F;K.full=[*K.A,a7,a8];K.all_y=B0;K.all_h=hv;K.all_g=Gi;K.hw=hw;K.h8=hd
    return K

def deltas(K,w,h,select=False):
    """Seventh divided by the true contracted proper hull."""
    y=K.Y[2:];z=K.h[2:]
    p=fit([Z,*y],[Z,*z]);M=hull([Z,*y])
    T=lambda f:K.T(f)-6*f(I)
    s=T(M)
    c0=(J(M)+p*s).quo(M,True)
    qq=(X**2*p).quo(M)
    rr=[p,X*p,(X**2*p-M*qq).cut(4)]
    V=[u-T(l)for u,l in zip((K.Q,K.R,K.S),rr)]
    BB=[(J(l)-p*v).quo(M,True)for l,v in zip(rr,V)]
    den=w*V[0](w)-V[1](w)
    if select:
        e=(w*BB[0](w)-BB[1](w))/den
        h=p(w)+e*M(w)
    else:
        e=(h-p(w))/M(w)
    t=c0(w)+e*s(w)
    EE=[e,w*e,w*w*e+qq(w)]
    F=[t*b-e*u(w)+v(w)for b,u,v in zip(EE,V,BB)]
    return F,e,h,t,M(w),den
