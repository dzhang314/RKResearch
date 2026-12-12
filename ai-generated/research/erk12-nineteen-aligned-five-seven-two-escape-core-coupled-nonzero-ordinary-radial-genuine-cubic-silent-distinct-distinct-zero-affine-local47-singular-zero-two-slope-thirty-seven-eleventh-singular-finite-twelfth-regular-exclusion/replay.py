from pathlib import Path
from hashlib import sha256
from contextlib import redirect_stdout
from io import StringIO
from sympy import Poly,symbols

base=Path(__file__).resolve().parent.parent
pins=[["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-two-slope-thirty-seven-eleventh-second-jet","23eab5883727c4340edf03995bcc29053cc502d5f4f668d2ade80dad316f0250"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-two-slope-thirty-seven-eleventh-singular-finite-twelfth-row","fa0186a15489c4327b9f39650124e9351483378e3b18f991ad94c2d114a6f2e7"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-two-slope-thirty-seven-eleventh-singular-grade-seven","81898c95019141d52395579c609a32562eb6ab65a527f94fa414af3fa21f5d52"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-two-slope-thirty-seven-eleventh-singular-balance","bb5b6238d3e04c98c1f3a0d14238f95ce2a2e625b1bd00c9a1029ce23311a14a"]]
for d,h in pins:
    assert sha256((base/d/'SHA256SUMS').read_bytes()).hexdigest()==h
f=base/pins[0][0]/'replay.py'
assert sha256(f.read_bytes()).hexdigest()=='aff164bfd65eaa81d2da925c03df8482b53ae34f83106cafbc4f5c6938f4a4cb'
D={'__file__':str(f)}
out=StringIO()
with redirect_stdout(out):
    exec(compile(f.read_text(),str(f),'exec'),D)
assert out.getvalue()==(f.parent/'replay.expected.txt').read_text()
S,K,L,R,X,Y,J,jx,jdelta,Q,T,P,m,Dg,Hg,G1,I,H,Mn,U,zs=(D[k]for k in
    ('S','K','L','R','X','Y','J','x','delta','Q','T','P','m','Dg','Hg','G1','I','H','Mn','res','Yloss'))
q,e0,aw,bw,Cs=(D[k]for k in ('q','e0','ar','br','Cs'))
p0=P.a[0].get((0,),L.zero)
q0,t0,m0=Q.a[0],T.a[0],m.a[0]
L2=(Dg+jdelta*Hg).a[2]
Kh=(jdelta*P-G1)
assert Kh.a[0]==Kh.a[1]==R.zero
assert Kh.a[2]==-(X-1)*(3*X*X+154*X+181+160*q*(X+1))/120
assert L2(L(2))==L(3)/400
assert L2[6,]==3*q/5+L(543)/800 and L2[5,]==-16*q/5-L(727)/200
delta=X-2
C2=D['quo'](J(U),J(X-zs)).a[0]
assert C2==(16*Y*Y+7*Y+6)*X*X+(15*Y*Y+25*Y+5)*X+22*Y*Y-16*Y-12
assert S['norm_ext'](C2[2,])!=K.zero
cw=[a.a[0].get((0,),L.zero)for a in Cs[2]]
adj=[p(zs)for p in Mn]
cstar=S['dot'](cw,adj)
assert S['norm_ext'](cstar)!=K.zero
theta=-e0*cstar/(2*(zs-2))
assert S['norm_ext'](theta)!=K.zero
print('true theta/s² unit norm from original W adjugate',S['norm_ext'](theta),flush=True)

old_inv=lambda h,b:D['inv2'](J(h),J(b)).a[0]
old_rem=lambda h,b:D['rem'](J(h),J(b)).a[0]
vT,wT=D['VT'].a[0],D['WT'].a[0]
vh,wh=old_rem(D['f0'](jx).a[0],q0),old_rem(D['wh'](jx).a[0],q0)
YV,YW=(D[k].a[0].get((0,),L.zero)for k in ('YV','YW'))
LL1=L2(L.one)/4
LLY=L2(Y)/(4*(Y-2)**2)
LLQ=old_rem(L2*old_inv(4*delta*delta,q0),q0)
LLT=old_rem(L2*old_inv(4*delta*delta,t0),t0)
assert YV==-L.one/(Y-2) and S['norm_ext'](YV)!=K.zero
head=[(L.one,L.one,L.zero,LL1),(L(2),L(-4),L.zero,L.zero),
      (L(2),L.zero,-L(4)/3,L.zero)]
late=[(q0,vh,wh,LLQ),(t0,vT,wT,LLT)]
def vals(fun):
    h=[fun(*a)for a in head]
    for poly,v,w,ll in late:
        r=fun(X,v,w,ll)
        if isinstance(r,list):
            pp=[old_rem(a,poly)for a in r]
            h.extend([[p.get((i,),L.zero)for p in pp]for i in range(2)])
        else:
            p=old_rem(r,poly)
            h.extend(p.get((i,),L.zero)for i in range(2))
    h.append(fun(Y,YV,YW,LLY))
    return h
def fv(x,v,w,ll):
    return [p0,*[x**i*v for i in range(6)],p0*(x-2)*(x-zs)*ll]
G=vals(fv)
gd=S['det'](G,L.one)
assert S['norm_ext'](gd)!=K.zero
print('regularized original eight-row determinant norm, whole tenth cubic',S['norm_ext'](gd),flush=True)
BB,GG=D['bb'],D['gg']
N0,D0=D['N'].a[0],D['D'].a[0]
old_m0=(Y-2)*(N0(Y)-D0(Y)*YV)/(12*(-L(10)/9))
old_m1=Y*old_m0
M=S['Ext'](Poly.from_dict(C2.monic().to_dict(),symbols('X12'),domain=L))
Z=M.generator
ev=lambda p:sum((M(v)*Z**j for (j,),v in p.items()),M.zero)
norm=lambda v:S['norm_ext'](S['norm_ext'](v))
den=ev(I)
assert norm(den)!=K.zero and norm(Z-2)!=K.zero
V=ev(H)/den
assert V==-M.one/(Z-2)
W=M(p0)-ev(m0)*V
moms=[ev(p)/den for p in Mn]
G2=ev(Kh.a[2])/(Z-2)
L12=3*(G2-M(e0)/(M(3)/2)*(ev(aw[2].a[0])+ev(bw[2].a[0])*V+S['dot'](list(map(M,cw)),moms)))/4
F=[M(p0),*[Z**i*V for i in range(6)],M(p0)*(Z-2)*(Z-M(zs))*L12]
f1=M(p0)*(Z-2)*L12
for k,Tk in enumerate((lambda x,v,w:x**6,lambda x,v,w:x**3*v,lambda x,v,w:x*w)):
    ft=D['fit'](Tk)
    c=[p.a[0].get((0,),L.zero)for p in ft]
    cm=list(map(M,c))
    prim=lambda x,j=k:x**7/7 if j==0 else x*0
    a=lambda x,v,cc=c:S['dot'](cc,GG(x,v))-prim(x)
    at=lambda x,v,cc=cm:S['dot'](cc,GG(x,v))-prim(x)
    dr=lambda x,v,w,cc=c:Tk(x,v,w)-S['dot'](cc,BB(x,v))
    do=old_rem(dr(X,vT,wT),t0)
    d=[do.get((i,),L.zero)for i in range(2)]+[dr(Y,YV,YW)]
    gamma=-2*S['dot'](d,adj)/(p0*e0*cstar)
    rr=vals(lambda x,v,w,ll:a(x,v)-gamma*p0*(x-2)*ll)
    rr[-1]+=old_m0*d[0]+old_m1*d[1]
    cf=S['solve'](G,rr,L.one)
    if cf is None:
        cf=[]
        for j in range(8):
            b=[row[:]for row in G]
            for i in range(8):
                b[i][j]=rr[i]
            cf.append(S['det'](b,L.one)/gd)
    assert [S['dot'](row,cf)for row in G]==rr
    residual=at(Z,V)+(Z-2)*S['dot'](list(map(M,d)),moms)-M(gamma)*f1-S['dot'](list(map(M,cf)),F)
    print('whole regular cubic-times-quadratic actual upper residual norm',k,norm(residual),flush=True)
