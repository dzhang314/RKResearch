from mass import *
def trf(f):return 3*co(f,0,0)+4*co(f,0,1)+18*co(f,0,2)
def nn(a):
 b=rd(a*a-trf(a)*a+(trf(a)**2-trf(rd(a*a)))/2);n=rd(a*b);assert n.degrees()[0]==0;return b,n
def qr(f,a):
 if a.degrees()[0]==0:
  v,w=divmod(f,a)
  if not w:assert rd(v*a)==f
  return v,w
 b,n=nn(a);v,w=divmod(rd(f*b),n)
 if not w:assert rd(v*a)==f
 return v,w
def pay(f,gs):
 now=[]
 for nm,g in gs:
  if g==0:raise Exception('guard')
  e=0
  while f:
   v,rem=qr(f,g)
   if rem:break
   f=v;e+=1
  if e:now.append((nm,e))
 return f,now
@lru_cache(None)
def use():
 ms,rs,gs,cols,others=build();S,T,R=others;o=dict(gs);U=t+1;d2=o['d2'];e=X*X-4*X+2
 L=X**4-2*U*X**3+Q(9,7)*U**2*X**2-Q(2,7)*U**3*X+U**4/70;H=(6-18*X+9*X*X-X**3)/8;l=2*(X-3)*L%e;D=div(L-l*H,e);d1=co(D,4,1);qh=d2*X*X+d1*X+d2*p;shell=e.resultant(qh,4);shell,ee=dd(shell,d2);print('shell canonical',shell.degrees(),ee,flush=True);gs=list(gs)+[('shell',shell)]
 assert all(qr(z,shell)[1]==0 for z in ms);ms=[qr(z,shell)[0] for z in ms];m0,m1,m2,mu,tau=ms
 c=t-u;k=1+2*u-u*u;sh=lambda f:rd(mu*co(f,2,0)+tau*co(f,2,1))
 sw,tw,rw=map(sh,(S,T,R));sc,st,tc,tt=at(sw,c),at(sw,t),at(tw,c),at(tw,t);WC=rd(sum((m*v for m,v in zip((m0,m1,m2),cols)),zero));A=rd(2*sc*tt-k*st*tc);B=rd(sc*at(WC,c)-tc**2);Hn=rd(st*at(WC,t)-tt**2)
 aa,bb,cc=m0,m1,m2;ff,ee,dd0=[co(rw,4,j) for j in range(3)];RR=rd(rd(aa*ff-cc*dd0)**2-rd(aa*ee-bb*dd0)*rd(bb*ff-cc*ee));print('true sixth quartic resultant input',RR.degrees(),len(RR.to_dict()),flush=True)
 resp=[]
 for z in (A,B,Hn,RR):
  f,ee=pay(z,gs);resp.append(f);print('original true cardinal/physical-sixth projected parents',z.degrees(),ee,f.degrees(),len(f.to_dict()),flush=True)
 return resp,ms,gs
