"""Physical F12 literal rows attached on the nonzero old B4 fibre."""
import prerequisite
from front import A,O,Z,nz,zr,OPEN_PATH,PIN,pad,vals,ints,update,card
from bound import *
from ex_bound import moved
from hashlib import sha256
import json
def geom(emit=False):
    F=moved(emit)
    r,u,x0,y0,h,th,*_=F["xy"]
    old=[Z,r,u,x0,y0,h]
    s,x,y=u/r,x0/r,y0/r
    d=nz(F["det"]);ex,ey=F["ex"],F["ey"]
    ax=[ey[1]/d,-ey[0]/d];ay=[-ex[1]/d,ex[0]/d]
    def mix(v,ps):
        return [dot(v,c)for c in zip(*[pad(p,max(map(len,ps)))for p in ps],strict=True)]
    Px,Py=[mix(v,F["src"])for v in (ax,ay)]
    Lx,Ly=[mix(v,F["L"])for v in (ax,ay)]
    ky=r*I(Px,y)-val(Lx,y0)
    zr(r*I(Py,y)-val(Ly,y0))
    hx,hy=[-val(L,h)for L in (Lx,Ly)]
    fr,bo,q,w=guards(th)
    for a in (q,q-2,fr-1):nz(a)
    fun=lambda p:val(p,fr)-w*val(p,bo)
    for P,L in zip((Px,Py),(Lx,Ly),strict=True):
        zr(fun(P))
        for c in (r,u,x0):zr(r*I(P,c/r)-val(L,c))
    C0=poly([Z,Z,O,O],O);j=[fun(derivative([Z]*i+C0))for i in range(3)]
    pden=nz(s*j[0]-j[1]);pp=(s*j[1]-j[2])/pden
    P0=derivative(poly([Z,Z,O,O,s,pp],O));pval=nz(val(P0,s));P0=sc(P0,1/pval)
    zr(fun(P0))
    op=OPEN_PATH.read_bytes();assert sha256(op).hexdigest()==PIN
    op=json.loads(op)
    def ev(p):
        a,b=p
        return val(list(map(A,a)),th)/nz(val(list(map(A,b)),th))
    for p in op["pivots"]:nz(ev(p))
    mat=[[ev(p)/th for p in row]for row in op["A"]]
    D=[[th**j*ev(p)for p in row]for j,row in enumerate(op["Pi"])]
    mat.append(ints(D,s));q0=[-v for v in vals(D,s)]+[O]
    D=update(D,P0,q0,9)
    qx=[-v for v in vals(D,x)]+[O,Z];qy=[-v for v in vals(D,y)]+[Z,O]
    mat.append(ints(D,x))
    mat.append([v+ky*z/r for v,z in zip(ints(D,y)+[Z],qx[:-1],strict=True)])
    D=update(update(D,Px,qx,11),Py,qy,11)
    D=[[v/r**i for v in row]for i,row in enumerate(D)]
    mat=[[r*v for v in row]for row in mat]
    qh=[-v for v in vals(D,h)]+[O]
    ch=sc(F["K5"],1/nz(val(F["K5"],h)))
    mat.append([v+hx*a+hy*b for v,a,b in zip(ints(D,h),qx,qy,strict=True)])
    D=update(D,ch,qh,12)
    LO=[Lx,Ly,F["high"]];Qs=[pad(qx,12),pad(qy,12),qh];pi=[0,7,8,9,10,11]
    assert [len(row)for row in mat]==list(range(12))
    nz(det3([[val(L,c)for L in LO]for c in (r,x0,h)]))
    for i,c in zip(pi,old,strict=True):
        zr(sum(mat[i])-c)
        for j,v in enumerate(vals(D,c)):zr(v-int(i==j))
        for j,(v,n) in enumerate(zip(ints(D,c),pad(mat[i],12),strict=True)):
            zr(v-n-sum(val(L,c)*q[j]for L,q in zip(LO,Qs,strict=True)))
    Q4=F["Q4"];Jp=F["J5"];T=[O,-O];K6=F["K6"]
    M4=add([Z,Z]+Q4,sc([Z]+Jp,-O))
    for L in LO:
        for i in (0,1):zr(I(mul([Z]*i+mul(T,Q4),L),O))
    for L in LO[:2]:zr(I(mul(T,mul(M4,L)),O))
    eps=I(mul([Z]+T,mul(Jp,Jp)),O);assert eps>0
    zr(I(mul(T,mul(K6,Jp)),O)-eps)
    zr(I(mul(T,mul(K6,Q4)),O))
    zr(I(mul([Z]+T,mul(K6,Q4)),O)-eps)
    qr=[rat_root(Q4,*br,700)for br in ((".0513",".0516"),(".5925",".5929"),(".8780",".8782"),(".9530",".9534"))]
    R,alpha,G,h0,y0,theta,*_=F["init"]
    W=add(Jp,sc(mul([R-1,O],Q4),-O))
    for v in W[4:]:zr(v)
    W=W[:4];nz(W[-1])
    for c in qr:nz(val(W,c))
    p=mul(T,W);DX,rem=dv([I(p,O)]+[-w/(i+1)for i,w in enumerate(p)],O)
    zr(rem)
    for v in add(DX,sc(add(mul([alpha-1,O],W),sc(Q4,F["C"])),-O)):zr(v)
    for c in (h,y0):zr((c+R-1)*(c+alpha-1)-F["C"])
    test=mul(mul(T,Q4),mul([-h,O],primitive(poly([Z,r,u,x0],O))))
    zr(I(test,O))
    if emit:
        print("actual uneliminated slope -1 reverse relation and both old physical late contact roots")
        print("literal clock and full primitive row checks, y and h actual taps",ky.str(18),hx.str(18),hy.str(18))
        print("original F9 contact pivots",pden.str(17),pval.str(17),"actual Q4 roots",*[v.str(15)for v in qr])
    F.update(A=mat,D=D,L=LO,Q=Qs,phys=pi,old=old,Q4=Q4,T=T,eps=eps,qr=qr,highmodel=M4)
    return F
if __name__=="__main__":geom(True)
