from tiltsource import *
import tiltjets as ad
D=ad.D
from math import prod
ctx.dps=470
s=A('.75');cs=[(1-u)*s,u*s,s]
def var(r,js):
 n=ad.width=len(r);return [D(t,[O if i==j else Z for i in range(n)]if js else None)for j,t in enumerate(r)]
def certify(f,seed,scale='1e-150'):
 c=list(map(A,seed))
 for j in range(8):
  q,m=f(c);dv=sole(m,q);c=[(x-y).mid()for x,y in zip(c,dv)]
 rr,j=f(c);inv=M([[v.mid()for v in row]for row in j.tolist()]).inv();rad=A(scale);box=[v+A(0,rad)for v in c];disp=max(abs(n).upper()for n in inv*M([[v]for v in rr]));n=len(c);mt=M([[int(i==j)for j in range(n)]for i in range(n)])-inv*f(box)[1];lip=max(sum(abs(z).upper()for z in row)for row in mt.tolist())
 assert disp+rad*lip<rad,(disp.str(8),lip.str(8));return box,(disp,lip,j.det())
def rr(ls,js):return [v.v for v in ls],M([v.d for v in ls])if js else None
def sphere(c,js=True,ret=False):
 m,n=var(c,js);a=ad.hull([D(Z),D(s),m,n,D(O)])
 moment=lambda k:sum((co/(j+k+1)for j,co in enumerate(a)),D(Z))
 p=ad.lin([[moment(i+j)for j in range(4)]for i in range(4)],[-moment(i+4)for i in range(4)])+[D(O)]
 v0=sum((r*moment(j+4)for j,r in enumerate(p)),D(Z));v1=D(Z)
 from math import comb
 for j,co in enumerate(p):
  for k in range(j+1):v1=v1+co*comb(j,k)*(m-1)**k/(k+2)
 if ret:return P([v.v for v in p])
 return rr([v0,v1],js)
(mu,nu),srep=certify(sphere,['.20118808480134667','.5913483857108983'],'1e-235')
pm=sphere([mu,nu],False,True);ff0=[oldmark[j]*s**4 for j in (2,3,4)];q0,q1,eta=sole(M([[f,f*x,pm(x)]for f,x in zip(ff0,cs)]),[x*pm(x)for x in cs]);qm=P([q0,q1])
nz(qm(eta));nz(pm(-q0/nz(q1)));cn=[Z,s,mu,nu,O];T=hull0(cn)*pm;HT=P([sum((T[j]/(j-i)for j in range(i+1,10)),Z)for i in range(9)]);chi=lambda x:x*HT(s)/nz(s*HT(x));om=lambda x:HT(x)/nz(T.derivative()(x));fish=lambda x:pm(x)/nz(qm(x))
def rt(p,x):return bracket(p,x,'.000001',740)
zz=[rt(pm,x)for x in ('.06324633615','.38890407296','.82706468574','.93975885728')];pb=pm(1+(mu-1)*X);qb=qm(1+(mu-1)*X);mom=P([sum((pb[j]/(j-i+1)for j in range(i+1,5)),Z)for i in range(4)])
def mod(p,div):return divmod(p,div)[1]
mat=M([[mod((X-1)*mom*X**i,pb)[j]for i in range(4)]for j in range(4)]);H3=P(sole(mat,[-mod(X*qb,pb)[j]for j in range(4)]));H3=H3*(O/nz(H3[3]));rx=[rt(H3,x)for x in ('.0229207251','.2458934137','.7135111229')];term=[1-(1-mu)*j for j in rx]+[mu];hterm=hull0(term)
car=[hull0([Z,s]+zz[:i]+zz[i+1:])for i in range(4)];car=[p*(O/nz(p(z)))for p,z in zip(car,zz)];jj=[[p.integral()(z)-chi(z)*p.integral()(s)for p in car]for z in zz]
pstar=X*(X-s)*pm;js=pstar.integral();J0=[js(z)-chi(z)*js(s)for z in zz];qo=[qm(z)for z in zz];pd=[pm.derivative()(z)for z in zz];card=[-q**3/nz(om(z)*d**2*hterm(z))for z,q,d in zip(zz,qo,pd)]
def pair(v,der=True):
 a,b,z,k,l=var(v,der);fn=lambda x:(s*x-eta)*ad.pp(list(pm.coeffs()),x*s)/(ad.pp(list(qm.coeffs()),s*x)*s**4);fg=lambda x:ad.pp(list(pm.coeffs()),x*s)/ad.pp(list(qm.coeffs()),s*x)
 val=lambda pp,x:ad.pp(list(pp.coeffs()),x);ee=lambda x:[val(p,x)+fn(x)*val(q,x)for p,q in zip(Ps,Qs)];ww=lambda x:[val(p,x)+fn(x)*val(q,x)for p,q in zip(JP,B)]
 ea,eb,wa,wb=ee(a),ee(b),ww(a),ww(b);la=wa[0]/ea[0];bflow=fg(b)*val(K3,b)/(fg(a)*val(K3,a));wb=[wb0+bflow*(la*e-w)for wb0,e,w in zip(wb,ea,wa)]
 det=sum(((ea[i]*eb[(i+1)%3]-eb[i]*ea[(i+1)%3])*wb[(i+2)%3]for i in range(3)),D(Z));B5=[prod((D(x)-v for v in cs+[s*a,s*b]),start=D(O))for x in zz];L=[q*q/(d*h)for q,d,h in zip(qo,pd,B5)];D2=[(v-z)*(v-k)for v in zz];F2=[(v-z)*(v-l)for v in zz]
 w_0=sum((ar*sr/d for ar,sr,d in zip(L,J0,D2)),D(Z));w_l=sum((ar*sr/d for ar,sr,d in zip(L,J0,F2)),D(Z));base=[d*h/q for h,d,q in zip(B5,D2,qo)];outs=[sum((w*y for w,y in zip(row,base)),D(Z))for row in jj]
 w_1=sum((ar*v/d for ar,v,d in zip(L,outs,D2)),D(Z));scl=sum((w/(h*d*(v-l))for h,d,v,w in zip(B5,D2,zz,card)),D(Z));return rr([det,w_0,w_1,w_l,scl],der)
(a,b,z9,z10,z11),prep=certify(pair,['.6323709182423477','.018013949746727913','.06079129696982018','.7044128712184619','.8370780755098791'],'1e-130')
anc=cs+[a*s,b*s,z9,z10,z11];B6=hull0(anc[:6]);B8=hull0(anc);h12=B8*hterm;cq=fit0(zz,[-q**3/nz(om(v)*d*h12(v))for q,d,v in zip(qo,pd,zz)]);assert 0 in cq[3] and abs(cq[3])<A('1e-87'),cq[3]
kap=O/nz(cq[2]);tailp=P(cq.coeffs()[:3])*kap;fresh=[rt(tailp,x)for x in ('.29299276431','.94158969859')];rough=anc+fresh+term;G=hull0(rough);assert min(abs(x-y)for i,x in enumerate(rough)for y in rough[:i])>A('.001')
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
if __name__=='__main__':
 print('controls s,m,n,eta',*[v.str(11)for v in [s,mu,nu,eta]],'first contraction',[v.str(7)for v in srep]);print('head',*[v.str(10)for v in (a,b,z9,z10,z11)],'second',[v.str(6)for v in prep]);print('tail',[v.str(7)for v in term+fresh],'cq3',cq[3].str(6));print('rows',len(gen()[0]))
