from movingjets import *
(s,mu,nu,offset,th,a,b,z9,z10,z11,lam,beta,*zz),report=certify(ffq,init,'1e-185')
t=(1-mu)*(1+offset);cs=[s*(1-u),s*u,s];meas=[Z,s,mu,nu,O];A5=hull0(meas);mom=lambda j:(X**j*A5).integral()(O);pm=P(sole(M([[mom(i+j)for i in range(4)]for j in range(4)]),[-mom(j+4)for j in range(4)])+[O]);ff0=[oldmark[j]*s**4 for j in (2,3,4)];q0,q1,eta=sole(M([[f,f*x,pm(x)]for f,x in zip(ff0,cs)]),[x*pm(x)for x in cs]);qm=P([q0,q1]);nz(qm(eta));nz(pm(-q0/nz(q1)))
T=A5*pm;HT=P([sum((T[j]/(j-i)for j in range(i+1,10)),Z)for i in range(9)]);chi=lambda x:x*HT(s)/nz(s*HT(x));om=lambda x:HT(x)/nz(T.derivative()(x));fish=lambda x:pm(x)/nz(qm(x))
pb=pm(1-t*X);qb=qm(1-t*X);bm=[O]
for j in range(1,6):bm.append(bm[-1]*j/nz(th+j))
vp=P([sum((pb[j]*bm[j-i]for j in range(i+1,5)),Z)for i in range(4)]);mod=lambda a,div:divmod(a,div)[1]
mm=M([[mod((X-1)*vp*X**i,pb)[j]for i in range(4)]for j in range(4)]);H3=P(sole(mm,[-mod(X*qb,pb)[j]for j in range(4)]));H3=H3*(O/nz(H3[3]))
rx=[rt(H3,x)for x in ('.20494749','.52592079','.82186555')];term=[1-t*j for j in rx]+[1-t];hterm=hull0(term)
anc=cs+[s*a,s*b,z9,z10,z11];B6=hull0(anc[:6]);B8=hull0(anc);h12=B8*hterm;cq=fit0(zz,[-qm(v)**3/nz(om(v)*pm.derivative()(v)*h12(v))for v in zz]);assert 0 in cq[3] and abs(cq[3])<A('1e-120')
kap=O/nz(cq[2]);tailp=P(cq.coeffs()[:3])*kap;fresh=[rt(tailp,x)for x in ('.21181445','1.14185957')];rough=anc+fresh+term;G=hull0(rough);pstar=X*(X-s)*pm
def gen():
 def R(x):return x,kap*qm(x)**3/nz(pm(x)*G.derivative()(x)),(x-eta)*fish(x),fish(x)
 def U(x):return x,om(x),Z,Z
 o=[U(Z),(s*u,Z,oldmark[1]*s**4,oldmark[1]*s**4/nz(s*u-eta)),R(cs[0]),R(cs[1]),R(s),U(s)]+[R(x)for x in anc[3:]]+[U(nu),R(fresh[0]),R(fresh[1]),U(mu)]+[R(x)for x in term[::-1]]+[U(O)]
 c,bt,f,gs=map(list,zip(*o));h=[Z,s**3*u**3/6]+[Z]*18
 ins=[fit0([Z,s]+zz,[Z,Z]+[B6(v)*v**i/nz(qm(v))for v in zz])for i in (0,1)]+[pstar]
 inqs=[divmod(B6*e-qm*p,pm)[0]for p,e in zip(ins,[P([O]),X,P([])])];ev=[];wv=[]
 for p,q in zip(ins,inqs):
  jp=p.integral();uu=fit0(zz,[qm(x)**2/B6(x)*(jp(x)-chi(x)*jp(s))for x in zz]);h0=-(p(c[1])+gs[1]*q(c[1]))/h[1];li=[p(x)+q(x)*g+hk*h0 for x,g,hk in zip(c,gs,h)];ww=[Z]*9+[jp(x)-chi(x)*jp(s)if 0 in g else B6(x)*uu(x)/qm(x)**2 for x,g in zip(c[9:],gs[9:])]
  ev.append(li);wv.append(ww)
 return c,bt,f,gs,h,ev,wv
