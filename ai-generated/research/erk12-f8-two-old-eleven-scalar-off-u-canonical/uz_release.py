"""Release B(u)=0 using the two original highest evaluation equations."""
from pathlib import Path
from hashlib import sha256
import os,sys
base=Path(os.environ.get("RK_LIVE_U_CONTACT",str(Path(__file__).resolve().parent.parent/"erk12-f8-two-old-eleven-scalar-live-u-contact")))
assert sha256((base/"MANIFEST.sha256").read_bytes()).hexdigest()=="4cce499fc6d62411f0b98544a112d6c6ba9d0b01d2780b0730fb016c043f2721"
for r in (base/"MANIFEST.sha256").read_text().splitlines():
    h,k=r.split()
    assert sha256((base/k).read_bytes()).hexdigest()==h
sys.path.insert(0,str(base))
from uz_live import ar,gauss,cross,dot,sum_poly
from uz_contact import dual,Qh
from math import prod

def gen(p,s,u,t,vt,F):
    mul,lp,nd,ev,ip,J,dv=ar(F)
    z,o,tau=F(0),F(1),1/p
    hp=(o/6-(1-s)**2/s)/8
    hs=(s*s/2-s**3/3)/8
    j0=[z,z,-s/2,(1+s)/3,-o/4]
    lin=lambda f,g,y:(f*(y-s)-g*(y-1))/(1-s)
    Lp=(1-p)*ev(j0,o)/hp
    Ls=(1-p*s)*ev(j0,s)/hs
    L=lambda y:lin(Lp,Ls,y)
    hu=(1-p*u)*ev(j0,u)/L(u)
    ys=[o,s,u,t];ps=[p*y for y in ys]
    Z=nd([z,o,s,u])
    HD=[z]*4
    for i,(y,vl)in enumerate(zip(ys[:3],[hp,hs,hu])):
        q=nd(x for j,x in enumerate(ys[:3])if i!=j)
        for j,v in enumerate(q):HD[j+1]+=vl*v/(y*ev(q,y))
    q=[Z,[-4*x for x in j0],HD];Jq=list(map(ip,q))
    ddx=[ev(q[0],t),ev(q[1],t)+4*L(t)/vt,ev(q[2],t)-(1-p*t)/vt]
    ii=[[v/p**j for j,v in enumerate(qi)]for qi in Jq]
    R=[lp(ii[i],ii[0],-ddx[i]/ddx[0])for i in (1,2)]
    E=nd(ps);C=[nd(y for j,y in enumerate(ps)if i!=j)for i in range(4)]
    K=nd([z,o])
    def row(r):
        B=[[]for _ in range(5)]
        for j in range(5):
            g0,g1,gu,gt=[J(mul(mul(v,K),[-r,o]),j)for v in C]
            A0,A1=g0*hp/(1-p),g1*hs/(1-p*s)
            B[0].append(J(mul(R[0],K),j))
            B[1].append(J(mul(R[1],K),j))
            B[2].append(J(mul(mul(E,K),[-r,o]),j))
            B[3].append(gu*ev(j0,u)-L(u)*lin(A0,A1,u))
            B[4].append(gt-vt*lin(A0,A1,t))
        return B
    return dict(p=p,s=s,u=u,t=t,tau=tau,vt=vt,hu=hu,L=L,lin=lin,dp=hp,ds=hs,dx=ddx,
            q=q,Jq=Jq,jj=ii,row=row,ys=ys,ps=ps,K=K,E4=E,J0=j0)

def core(p,r,v,u,t,vt,A,B,C,s,F):
    mul,lp,nd,ev,ip,J,dv=ar(F)
    z,o=F(0),F(1)
    k=gen(p,s,u,t,vt,F)
    M=k['row'](r)
    W,piv=gauss([v[:4]for v in M[:4]],[-v[4]for v in M[:4]])
    W+=[o]
    rs=[dot(q,W)for q in M]
    ps=k['ps'];ys=k['ys'];K=k['K'];L=k['L'];lw=mul(K,W)
    Y=[*ps,r,A,B,C,v];mesh=[*Y,z,o]
    # Actual N cofactor from W for all five old scalar labels.
    g=[J(mul(nd(b for j,b in enumerate(Y[:5])if i!=j),lw))for i in range(5)]
    q,dx=k['q'],k['dx']
    b0,b1=g[0]*k['dp']/(1-p),g[1]*k['ds']/(1-p*s)
    bprime=(b0-b1)/(1-s);root=(s*b0-b1)/(b0-b1)
    Bf=lambda y:k['lin'](b0,b1,y)
    Q0=[nd(x for j,x in enumerate(ys)if i!=j)for i in range(4)]
    def highest(U):
        out=[]
        for j,f in enumerate(q):
            vx=[-gi*ev(f0,y)-f[3]*L(y)*Bf(y)for gi,y,f0 in zip(g,ys,[k['Jq'][j]]*4)]
            out.append(sum(c*ev(P,U)/ev(P,y)for c,P,y in zip(vx,Q0,ys)))
        return out
    Hr=highest(root);H1=highest(1/p)
    rat=Hr[1]/H1[1]
    high=[Hr[i]-rat*H1[i]for i in (0,2)]
    y=r/p
    dxr=[g[4]*ev(f,y)for f in q];dxr[1]+=4*L(y)*Bf(y);dxr[2]-=(1-r)*Bf(y)
    star=cross(dx,dxr)
    Pr=sum_poly([[v*x for x in f]for v,f in zip(star,k['jj'])],lp)
    six=J(mul(mul(Pr,K),dv(W,v)))
    # The four W-root equations give exactly the original eleven-node
    # cofactor data at the true root, even off the common-zero boundary.
    co=[J(nd(v for j,v in enumerate(mesh)if i!=j))for i in range(9)]
    xx=[o-y for y in Y]
    sig,pivS,_,WW=dual(Y,co,p*root,o,rat,F)
    H=list(map(Qh,xx))
    i,j,l=5,6,7
    xJ,xL=xx[j],xx[l]
    V=lambda i:[H[i][e+2]-(xJ+xL)*H[i][e+1]+xJ*xL*H[i][e]for e in range(2)]
    hk,hj,hl=V(i),V(j),V(l)
    det=lambda a,b:a[0]*b[1]-a[1]*b[0]
    tail=sig[l]*det(hj,hk)-sig[i]*det(hj,hl)-sig[j]*det(hl,hk)
    G=[rs[4],ev(W,v),six,*[ev(W,y)for y in (A,B,C)],*high,tail]
    E=[sig[l]*(H[j][i+1]-xL*H[j][i])-sig[j]*(H[l][i+1]-xL*H[l][i])for i in range(3)]
    Es=[sig[j]*(H[l][i+1]-xJ*H[l][i])-sig[l]*(H[j][i+1]-xJ*H[j][i])for i in range(3)]
    return G,dict(E=E,Es=Es,xL=xL,xJ=xJ,k=k,root=root,rat=rat,H1=H1,Hr=Hr,Bu=Bf(u),Y=mesh,co=co,
                  g=g,star=star,piv=piv,pivS=pivS,oldGap=p*(root-u),rx=y,sig=sig,W=W,rs=rs)

def Cpol(b):
    return [
      -6*(b-1)*(150*b**6+1650*b**5-10475*b**4+22320*b**3-22860*b*b+11520*b-2304),
      -6*b*(b-1)*(20*b*b-45*b+24)*(105*b**3-310*b*b+300*b-96),
      -6*b*b*(b-1)*(5*b-4)*(20*b*b-45*b+24)**2,
      -b**3*(20*b*b-45*b+24)**2*(30*b*b-55*b+24)]
def contacts(E,xL,b):
    C=Cpol(b)
    f=[C[i+1]-xL*C[i]for i in range(3)]
    return [E[0]*f[i]-E[i]*f[0]for i in (1,2)],f

def canonical(*P,F,orient=1):
    V,m=core(*P[:-1],F)
    E=m['Es']if orient else m['E']; xL=m['xJ']if orient else m['xL']
    qq,fs=contacts(E,xL,P[-1])
    return [*V,*(q/(E[0]*fs[0])for q in qq)],dict(m,E0=E[0],fs0=fs[0],qq=qq)
