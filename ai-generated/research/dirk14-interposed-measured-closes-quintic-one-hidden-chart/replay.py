from parentinlet import *
R,X,Y,Z,MV=ctx.gens();Q=X**2-3*X+1
def lc(q,idx):
 d=q.degrees()[idx];z={}
 for t,a in q.to_dict().items():
  if t[idx]==d:
   t=list(t);t[idx]=0;z[tuple(t)]=a
 return ctx.from_dict(z)
def split(q,k):return q%Q,k%Q
def assertprop(q,g,idx,degree):
 q,g=split(q,g);a=lc(q,idx);assert q.degrees()[idx]==degree and (q-a*g)%Q==0 and Q.gcd(a)==1
def go():
 rr=[one,x,ys];fs=[one,fx/f1,fy/f1]
 rho=[one/(f*ev(hull([u for j,u in enumerate(rr)if j!=i]),t)) for i,(t,f)in enumerate(zip(rr,fs))]
 N=[sum((w*t**j for w,t in zip(rho,rr)),zero)for j in range(6)]
 v=[N[j+2]-e*N[j+1] for j in range(4)]
 eq=[(j+2)*(j+3)*v[j]-6*e**j*v[0]for j in range(1,4)]
 res=eq[0].n.resultant(eq[1].n,4)
 assert keys(res)=={'x','x + 1','x - 1','x^2 - x + 1','x^2 - 4*x + 1','5*x^2 - 14*x + 5',str(Q)}
 assert ((ys.n-ys.d*(X+1))%Q).is_zero()
 assertprop(eq[0].n,(MV-X-1)**2,4,2)
 for qq in eq:assert (subrat(qq,ys,4).n%Q).is_zero()
 print('first measured stage: original scalar moments and both mark equations force x^2-3x+1=0, e=y=x+1')
 # A new marked row can shift a genuine coefficient between the rough y and measured y.
 s=[zero,one,x,ys];f=[zero,f1,fx,fy];u=[];v=[]
 for k in (2,3,4):
  t,ft=s[k-1],f[k-1];ss=s[:k]
  u.append((appl(ss,[q**5 for q in ss],r**5,t,ft)-t**6/6)/ft)
  v.append(appl(ss,[a*b for a,b in zip(ss,f[:k])],r*fr,t,ft)/ft)
 U=interp(s[1:],u);V=interp(s[1:],v);M=e*f1;ss=s+[z];ff=f+[M]
 E0=appl(ss,[t**5 for t in ss],r**5,z,M)-z**6/6-M*ev(U,z)
 K0=(appl(ss,ff,fr,z,M)-M*lin(ll,z))/f1
 K1=(appl(ss,[t*u for t,u in zip(ss,ff)],r*fr,z,M)-M*ev(V,z))/f1
 rx=E0.n.resultant((K1-ys*K0).n,4)
 assertprop(rx,Z**4*(Z-1)**2*(Z-X)**2*(Z-X-1)**5,3,13)
 print('interposed measured donor split kept: new rough resultant has only origin and the three original rough abscissae')
 # A new measured m: origin, e=y, m have arbitrary unmarked taps, all removed by T=X(X-y)(X-m).
 H=hull([zero,ys,e]);a=[mom([zero]*j+H,e)for j in (0,1,2)]
 b=[sum((w*t**j*ev(H,t)for w,t in zip(rho,rr)),zero)for j in (0,1,2)]
 det=a[0]*b[1]-a[1]*b[0];assertprop(det.n,MV**3*(MV-X-1)**3,4,6)
 print('second measured stage: separate scalar masses retained, original minor proportional to m^3(m-y)^3')
 for q in [*eq,E0,K0,K1,det]:assert not (q.d%Q).is_zero()
 print('no real next physical stage with distinct required marks or distinct measured clocks')
if __name__=='__main__':go()
