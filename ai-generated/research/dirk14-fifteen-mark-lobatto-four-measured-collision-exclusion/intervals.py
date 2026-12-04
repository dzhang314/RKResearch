from numbers14 import *
import jets14 as ad
from flint import acb_poly
from math import prod
D=ad.D
def raw(c,js=True,extra=False):
 ad.width=4;s,m,a,b=[D(x,[O if i==j else Z for i in range(4)]if js else None)for j,x in enumerate(c)]
 c0=(-O/30+(a+b)/20-a*b/12)/(-O/20+(a+b)/12-a*b/6);xs=[a,b,c0,D(O)]
 ts=[D(O)-(D(O)-m)*v for v in xs]
 po=ad.hull([D(Z),s,m,D(O)])
 def nu(j):return sum((r/(i+j+1)for i,r in enumerate(po)),D(Z))
 cf=ad.lin([[nu(i+j)for j in range(5)]for i in range(5)],[-nu(i+5)for i in range(5)])+[D(O)]
 rr=[(1-u)*s,u*s,s];ff=[v*s**4 for v in [oldmark[j]for j in (2,3,4)]]
 qq=ad.fit(rr[:2],[ad.pp(cf,v)/y for v,y in zip(rr[:2],ff[:2])])
 fv=[ad.pp(cf,x)for x in ts];qv=[ad.pp(qq,x)for x in ts]
 et=lambda x,y: -O/20+(x+y)/12-x*y/6
 es=[et(b,c0),et(a,c0),et(a,b),O/5-(a+b+c0)/4+(a*b+a*c0+b*c0)/3-a*b*c0/2]
 eq=[ad.pp(cf,s)-ff[-1]*ad.pp(qq,s)]+[v*w*qv[-1]-fv[-1]*es[-1]*x*zz for x,v,w,zz in zip(xs[:3],fv,es,qv)]
 if extra:return [v.v for v in xs],P([z.v for z in cf]),P([z.v for z in qq]),[v.v for v in es]
 return [v.v for v in eq],M([v.d for v in eq])if js else None
seeds=[['1.0017005473','.38303595532','2.7150553590','.61874980236'],['.90407439609','-.07365957027','.46889567561','-.08613826712'],['.96778518822','.36974837255','2.62629236603','.63992303032'],['.81717048873','.45618875941','.09796472905','2.1711487391'],['.37584867834','.04503841842','.45067520004','.84218183403']]
def cert(seed):
 c=list(map(A,seed))
 for i in range(7):
  f,j=raw(c);g=sole(j,f);c=[(a-b).mid()for a,b in zip(c,g)]
 f,j=raw(c);cr=M([[v.mid()for v in row]for row in j.tolist()]).inv();box=[x+A(0,A('1e-180'))for x in c]
 d=cr*M([[v]for v in f]);op=M([[O if i==j else Z for i in range(4)]for j in range(4)])-cr*raw(box)[1]
 disp=max(abs(v).upper()for v in d);nm=max(sum(abs(v).upper()for v in row)for row in op.tolist())
 assert disp<A('1e-340') and nm<A('1e-135') and 0 not in j.det(),(disp,nm)
 return box,(disp,nm,j.det())
def pre(cc):
 xs,pp,qq,et=raw(cc,False,True);s,m=cc[:2];P0=pp(O-(O-m)*X);Q0=qq(O-(O-m)*X);f=lambda t:P0(t)/nz(Q0(t));vs=xs[:3];H=hull0(vs)
 ks=[H]+[fit0(vs,[-f(x)*x**j/nz(x)for x in vs])for j in range(2)];ss=[P([]),P([O]),X];NN=[];UU=[]
 for k,sr in zip(ks,ss):
  K=X*(X-1)*k;i0=K.integral();ip,rm=divmod(i0,X-1);assert all(0 in z and abs(z)<A('1e-155')for z in rm.coeffs())
  bb=fit0(vs,[-ip(x)/nz(f(x))for x in vs])
  n,nr=divmod(X*Q0*k+P0*sr,H);u,ur=divmod(Q0*ip+P0*bb,H);assert all(0 in z and abs(z)<A('1e-145')for z in nr.coeffs()+ur.coeffs());NN.append(n);UU.append(u)
 eq=[NN[0]*UU[j]-NN[j]*UU[0]for j in (1,2)]
 return P0,Q0,NN,UU,eq
def resultant(a,b):
 z=a.degree();w=b.degree()
 return M([[a[j-i]if 0<=j-i<=z else Z for j in range(z+w)]for i in range(w)]+[[b[j-i]if 0<=j-i<=w else Z for j in range(z+w)]for i in range(z)]).det()
