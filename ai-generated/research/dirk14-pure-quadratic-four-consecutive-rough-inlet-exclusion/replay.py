from upstream import *
R,X,Y,Z,J=ctx.gens()
def dens(v):return {str(p):m for p,m in v.factor()[1]}
def keys(v):return set(dens(v))
def mono(p):return p/p.leading_coefficient()
def equal(p,q):assert (p-q).n.is_zero()
def bind(q,var):
 return K(-q.subs({var:0}),q.derivative(var))
def unique_factor(p,xd,zd):return next(v for v,n in p.factor()[1]if v.degrees()[1]==xd and v.degrees()[3]==zd)
# No interpolation on the hidden clock: its tap is f_i/h even if its clock equals a rough abscissa.
def appl(nodes,vals,vhidden,t,ft):
 I=interp(nodes,vals);u=mom(I,t)+ft*(vhidden-ev(I,r))/h
 if len(I)>3:u=u+ka*ft*I[3]
 if len(I)>4:u=u+lin(bb,t)*ft*I[4]
 return u
def quadco(q):
 h=q.derivative('e').derivative('e')/2
 return h,q.derivative('e').subs({'e':0}),q.subs({'e':0})
def go():
 # Low shape at rows 3--5. Recompute the actual cubic and marked constraints before dividing by the scalar moment.
 B3=lin(bb,y);L3=lin(ll,y);fvar=e*f1;s3=[zero,one,x,y];H=hull(s3)
 t3=ev(H,r)/h-B3+(1+x+y)*ka
 eqc=fvar*t3-mom(H,y);eqm=(appl(s3,[zero,f1,fx,fvar],fr,y,fvar)-fvar*L3)/f1
 prec=eqc.n.resultant(eqm.n,4);S=(X**2-4*X+1)*Y+X*X+X
 assert mono(prec)==mono((X-2)*(Y-1)**2*(X-Y)**2*S**2*Y**4)
 equal(ys,bind(S,'y'));Q=X**2-3*X+1
 tc=subrat(t3,ys,2);assert keys(tc.n)=={'x','x + 1','r - 1',str(Q)}
 B,A,C=quadco(subrat(eqm,ys,2).n);assert ((A*A-4*B*C)%Q).is_zero();ff=fy/f1
 assert ((2*B*ff.n+A*ff.d)%Q).is_zero() and (B%Q).gcd(Q)==1
 equal(subrat(subrat(eqc,ys,2),ff,4),zero);equal(subrat(subrat(eqm,ys,2),ff,4),zero)
 assert keys(ff.n)=={'x - 2','x + 1','x','5*x^2 - 14*x + 5'} and keys(ff.d)=={'x^2 - 4*x + 1'}
 print('third rough linear and marked resultant: scalar shape squared; Lobatto singular original marked quadratic has one double root')
 # Fit the two required quadratics on the first three roughs from original causal coefficients.
 s=[zero,one,x,ys];f=[zero,f1,fx,fy];u=[];v=[]
 for k in (2,3,4):
  t,ft=s[k-1],f[k-1];ss=s[:k]
  u.append((appl(ss,[z**5 for z in ss],r**5,t,ft)-t**6/6)/ft)
  v.append(appl(ss,[i*j for i,j in zip(ss,f[:k])],r*fr,t,ft)/ft)
 U=interp(s[1:],u);V=interp(s[1:],v)
 ss=s+[z];fv=f+[fvar];E=appl(ss,[w**5 for w in ss],r**5,z,fvar)-z**6/6-fvar*ev(U,z)
 K0=(appl(ss,fv,fr,z,fvar)-fvar*lin(ll,z))/f1
 K1=(appl(ss,[a*b for a,b in zip(ss,fv)],r*fr,z,fvar)-fvar*ev(V,z))/f1
 for w in (E,K0,K1):assert w.d.degrees()[4]==0 and w.n.degrees()[0]==w.d.degrees()[0]==0
 assert E.n.degrees()[4]==1 and K0.n.degrees()[4]==K1.n.degrees()[4]==2
 D=K(E.n.derivative('e'),E.d);a0=K(E.n.subs({'e':0}),E.d);equal(E,a0+D*e)
 # Nonzero linear coefficient. The only non-alias factors are a line and a quadratic in the fourth clock.
 ksub=[subrat(q,-a0/D,4)for q in (K0,K1)]
 p1,p2=unique_factor(ksub[0].n,6,1),unique_factor(ksub[1].n,6,2)
 alias=keys((z*(z-1)*(z-x)*(z-ys)).n)
 for k,p in zip(ksub,(p1,p2)):assert keys(k.n)==alias|{str(p)}
 reg=p1.resultant(p2,3);assert mono(reg)==mono(X**2*(X-1)**2*(X+1)**2*(X-2)**3*(2*X-1)**3*(X*X-4*X+1)**3)
 print('nonzero scalar coefficient: fourth mark elimination leaves only 0, 1, -1, 2, 1/2, x^2-4x+1')
 # Zero coefficient. Use the remaining original quadratics, with NO division by D or an original marked leading term.
 idx=K0.n.resultant(K1.n,4);j=unique_factor(idx,4,1)
 assert keys(idx)==alias|{str(j),'x','x + 1','x - 2','2*x - 1','x^2 - x + 1'}
 assert j.derivative('z').gcd(j.subs({'z':0}))==1
 zz=bind(j,'z');Ds=subrat(D,zz,3)
 assert keys(Ds.n)=={'x','x + 1','2*x - 1',str(Q)}
 assert keys((zz-ys).n)=={'x','x + 1',str(Q)}
 print('zero scalar coefficient: real quadratic resultant gives one fourth clock; residual x^2-3x+1 forces z=y')
 # Justifying original denominators in the merged-hidden formulation.
 expected={'r','r - 1','x','x - 1','x + 1','x - 2','2*x - 1','x^2 - 4*x + 1','5*x^2 - 14*x + 5'}|alias
 for w in U+V+[D,a0,K0,K1]:assert keys(w.d)<=expected
 # Fourth rough equal to origin: original scalar action on H and XH, no four-abscissa division.
 h4=hull(s);b0=lin(bb,zero);c0=ev(h4,r)/h-(ka*h4[3]+b0)
 c1=r*ev(h4,r)/h-(ka*h4[2]+b0*h4[3]+U[0])
 assert keys(c0.n.gcd(c1.n))=={'x','x + 1','r - 1'}
 # If the third rough were zero, the true c^3 moment forces exactly the impossible second-rough denominator.
 sh=hull([zero,one,x]);piv=ev(sh,r)/h-ka
 assert keys(piv.n)=={'r - 1','2*x - 1'} and keys(mom(sh,x).n)=={'x','x - 2'}
 print('original degree-three to degree-five constraints exclude third/fourth rough equal to measured origin')
 print('hidden abscissa need not differ from the later rough clocks; only r=0,1 is excluded')
if __name__=='__main__':go()
