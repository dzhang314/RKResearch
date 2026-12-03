"""Actual F12+7 13-label Jacobi raw release to the next ordinary order."""
from pathlib import Path
from hashlib import sha256
from os import environ
import sys
R=Path(environ.get("RK_RESEARCH_DIR","/tmp/rk-moving/ai-generated/research"))
P=R/"erk12-f12-seven-raw-jacobi-nineteen-nine"
if not P.is_dir():P=Path(__file__).resolve().parent.parent/P.name
m=(P/"MANIFEST.sha256").read_bytes()
assert sha256(m).hexdigest()=="2584d0931fe884e58597c015fe76213a0a2cbd9be12fc400ad1aa9756ebe0dad"
for line in m.decode().splitlines():
    h,n=line.split();assert sha256((P/n).read_bytes()).hexdigest()==h
sys.path.insert(0,str(P))
from build import A,O,Z,J5,bound,geom,nz,zr,val,dot,mul,I,nodal,card,su3,ints,pad,det2,det3
import bound_open
sys.path.pop(0)

def build(emit=False,clocks=None,param=None,e0=None):
    S=geom(); mat=S["A"];D=S["D"];old=S["old"];Lo=S["L"];Qs=S["Q"];K=S["K6"];E=S["E"]
    y1=bound(J5,"0.08488","0.08490");y2=bound(J5,"0.73442","0.73443")
    if clocks is None:clocks=list(map(A,(".14",".35",".62","1.23")))
    if param is None:param=A(".2")
    if e0 is None:e0=2*I([Z]*3+mul(E,K))
    raw=[y1,y2]+clocks+[O]; T=[O-x for x in raw]
    nodes=old+raw
    w=[]
    for i in range(13):
        Ca=card(nodes,i)
        w.append(I(Ca)+e0*Ca[-1])
    wo=w[:6];lam=w[6:]
    assert all(0 not in v for v in w)
    for j in range(13):zr(dot(w,[x**j for x in nodes])-O/(j+1)-(e0 if j==12 else Z))
    RC=[card(raw,j)for j in range(7)]
    V=[[I(mul(f,C))/l for C,l in zip(RC,lam,strict=True)]for f in Lo]
    for vv in V[:2]:
        for i in range(2,6):zr(vv[i])
    dlow=nz(det2(V[0][:2],V[1][:2]))
    k=[val(K,x)for x in raw[:6]]
    u=[l*x for l,x in zip(lam,k)]
    eta_d=-lam[5]*T[5]**2/2
    W=[[k[i]for i in range(2,6)], [raw[i]*k[i]for i in range(2,6)],
       [V[2][i]for i in range(2,6)]]
    eta=[Z,Z]+su3([v[:3]for v in W],[-eta_d*v[3]for v in W])+[eta_d]
    E0=[x/l for x,l in zip(eta,lam)]
    E_poly=[sum(E0[l]*RC[l][i]for l in range(6))for i in range(7)]
    for i,x in enumerate(raw[:6]):zr(val(E_poly,x)-E0[i])
    zr(val(E_poly,O))
    X0,X1=raw[2:4]
    Y0,Y1=[E0[i]/nz(val(E,raw[i]))for i in (2,3)]
    R_slope=nz((Y1-Y0)/(X1-X0))
    R_const=Y0-R_slope*X0
    for i in range(6):
        zr(E0[i]-val(E,raw[i])*(R_const+R_slope*raw[i]))
    for i in range(2,6):nz(eta[i])
    for j in (0,1):zr(dot(eta,[x**j*y for x,y in zip(raw,k)]))
    zr(dot(eta,V[2][:6]))
    M=[[Z]*7 for _ in range(7)]
    W0=[[T[j] for j in (2,3,4)],[T[j]**2 for j in (2,3,4)],[E0[j] for j in (2,3,4)]]
    for i in (0,1):
        v=su3(W0,[T[i]**2/2,T[i]**3/3,Z])
        for j,x in zip((2,3,4),v):M[j][i]=x
    M[5][4]=(T[4]**2/2+E0[4])/T[5]
    M[5][3]=param
    M[4][3]=(T[3]**2/2+E0[3]-T[5]*param)/T[4]
    r1=sum(u[i]*sum(E0[j]*M[j][i]for j in range(i+1,6))for i in (3,4))
    r2=sum(u[i]*(sum(T[j]**2*M[j][i]for j in range(i+1,6))-T[i]**3/3)for i in (3,4,5))
    W1=[[T[j]for j in (3,4,5)],[E0[j]for j in (3,4,5)],[T[j]**2 for j in (3,4,5)]]
    for j,v in zip((3,4,5),su3(W1,[T[2]**2/2+E0[2],-r1/u[2],T[2]**3/3-r2/u[2]])):M[j][2]=v
    for i in range(6):
        M[6][i]=T[i]-sum(M[j][i]for j in range(6))
    N=[[m*lam[i]/l for i,m in enumerate(row)]for row,l in zip(M,lam)]
    ds=[[sum(lam[j]*T[j]**k*N[j][i]for j in range(7))-lam[i]*T[i]**(k+1)/(k+1)
        for i in range(7)]for k in range(5)]
    for x in ds[0]+ds[2][:2]:zr(x)
    for x,y in zip(eta,ds[1]):zr(x-y)
    for i in (0,1):
        zr(sum(eta[j]*N[j][i]for j in range(6)))
    zr(dot(ds[2][:6],k))
    zr(sum(eta[i]*dot(N[i][:6],k)for i in range(6)))
    B0=[[v-val(f,x) for v,x in zip(VL,raw,strict=True)]for VL,f in zip(V,Lo,strict=True)]
    for j,c0 in enumerate(raw):
        rr=[value-sum(N[j][i]*val(p,raw[i])for i in range(j))+
            sum(u[j]*q[i]for u,q in zip(B0,Qs,strict=True))
                    for i,(value,p) in enumerate(zip(ints(D,c0),zip(*D,strict=True)))]
        mat.append(rr+N[j][:j]);zr(sum(mat[-1])-c0)
    b=[Z]*12
    for j,v in zip((0,7,8,9,10,11),wo,strict=True):b[j]=v
    b+=lam
    assert [len(v)for v in mat]==list(range(19))
    for j,row in enumerate(mat):
        for i in range(j):
            assert any(0 not in v-s for v,s in zip(row,pad(mat[i],j),strict=True))
    gap=min(nz(abs(x-y)).lower()for i,x in enumerate(nodes)for y in nodes[:i])
    if emit:
        print("strict 19 distinct actual rows; 13 distinct live scalar weights; first two raw clocks at the Q2 roots")
        print("true Q2 donor rank, actual eta allocation pivot",dlow.str(19),det3([v[:3]for v in W]).str(18))
        print("actual Q2-column and remaining raw pivots",det3(W0).str(18),det3(W1).str(18),"min clock gap",gap.str(8))
        print("original eta K, eta CK, eta Vh, rho K, eta NK and two literal Q2 column payments")
        print("actual affine multiplier slope of T Q2",R_slope.str(18))
    S.update(raw=raw,lam=lam,N=N,ds=ds,k=k,act=V,eps=e0,gaps=gap,w=w,eta=eta,E0=E0,Hpoly=E_poly)
    return mat,b,S
if __name__=="__main__":build(True)
