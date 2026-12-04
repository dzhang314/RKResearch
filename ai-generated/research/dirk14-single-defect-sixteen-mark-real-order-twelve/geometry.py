from arithmetic import *
oldx=[Z,u,1-u,u,O,O];h2=u**3/6;oldmark=[Z,u*h2/2,(1+A(5).sqrt())/1800,(1-A(5).sqrt())/1800,-O/180,Z]
N=X*(X-1)*(X*X-X+O/5);K3=(X-u)*(X-1+u)*(X-1);Ps=[N,X*N,-X*(X-1)*(2*X-1)*(O/180)];Qs=[P([]),P([]),X-1];B=[(X-1)*(O*18/5),6*X**2-X*(36*O/5)+6*O/5,-X**2+X*(3*O/2)-O/2];JP=[p.integral()for p in Ps]
def EE(x,z):return [p(x)+z*q(x)for p,q in zip(Ps,Qs)]
def WW(x,z,B):return [p(x)+z*q(x)for p,q in zip(JP,B)]
def pair(a,fa,b):
 e0=EE(a,fa);w0=WW(a,fa,B);lam=w0[0]/nz(e0[0]);bb=[B[0]]+[p+(lam*e-w)/nz(fa*K3(a))*K3 for p,e,w in zip(B[1:],e0[1:],w0[1:])]
 def det(z):return M([e0,EE(b,z),WW(b,z,bb)]).det()
 q=det(Z);z=det(O);m=det(-O);aa=(z+m)/2-q;bb0=(z-m)/2;di=bb0*bb0-4*aa*q
 if not di>0:return []
 return [(z,bb)for sg in(-1,1)for z in[(-bb0+sg*di.sqrt())/nz(2*aa)]]
def grid3(a,fa,b,fb,cc,k,level):
 m,uu=[Z,s,rts[0]],rts[1:];r=[(1-u)*s,u*s,s,a*s,b*s];z=[oldmark[j]*s**4 for j in(2,3,4)]+[fa*s**4,fb*s**4]
 S=fit0(r,[k*T0(x)/nz(y)-y for x,y in zip(r,z)])
 def clk(x):
  dx=S(x)**2+4*k*T0(x)
  if not dx>0:raise ValueError('mark not real')
  # the branch which is -S at k=0.
  yy=(-S(x)+(1 if S(x)<0 else -1)*dx.sqrt())/2
  return x,yy
 tt,zz=clk(cc*s);r.append(tt);z.append(zz);t,z0=clk(O);known=r+[t];fknown=z+[z0];K=hull0(uu);F4=fit0(uu,[-O/H_0(q)for q in uu])
 # The eight unknown coefficients F4+K*P2,L4 satisfy seven marked interpolations, leaving one knob.
 mat=[[K(t)*t**j for j in range(3)]+[-z*t**j for j in range(5)]for t,z in zip(known,fknown)]
 ls=sole(M([row[:7]for row in mat]),[-F4(t)-row[7]*level for t,row in zip(known,mat)])
 F=F4+K*P(ls[:3]);L=P(ls[3:]+[level]);G=F**2+S*F*L-k*T0*L**2;return m,uu,known,fknown,S,F,L,G
A0,fa0,b80,c90,kg,level=[A(x)for x in('.457','.015283994452697356','.87389','.83587','.001','10000')]
fb,BB=pair(A0,fa0,b80)[0];assert A('.06105634')<fb<A('.06105635')
mset,uu,known,knownz,SS,F,L,G=grid3(A0,fa0,b80,fb,c90,kg,level);quot=divmod(G,hull0(known))[0]
ttix=[-1.715924039,.036221617,.158557111,.330764486,.454549360,.584989405,.863313872,.953180890,1.353537377]
rr=[root(quot,t,'1e-6')for t in ttix];allr=known+rr
def rough(t,z=None):
 z=F(t)/nz(L(t))if z is None else z
 n=[t-x for x in allr if 0 not in t-x];assert len(n)==15
 return t,kg*L(t)/nz(z*G[16]*prod(n,start=O)),z
def meas(t):return t,(H_0(t)+O/nz(F(t)))/nz(T0.derivative()(t)),Z
