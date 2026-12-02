from system import *
import types
JP=R/'sdirk-nine-seven-edge-third-zero-signed-parameter-excluded';sys.path.insert(0,str(JP))
def quartet(q,u,z,E,t,cn):
 o,e=cn(0),cn(1);iv=lambda f:e/f;I=7*q;c=3*q;g=curve.head(q,u,I,z,cn,iv);H=g['old'];U=curve.fac(H[:4]);uc=curve.ev(U,c);w=g['sc'];L=g['L'];M=g['m'];l3=L(3);S=[t[1],-t[0]*g['Y'],t[0]*g['D']];a,b=g['B'](o),g['B'](e);B=[t[0]*i+t[1]*(j-i)for i,j in zip(a,b)];psi=lambda f:M(2,curve.mul(S,f))-M(3,curve.mul(B,f));ast=M(3,curve.mul(E,l3));ds=psi(l3);out=[]
 for j,h in enumerate(H):
  if j==4:a,d,r4=w*ast,w*ds,M(4,U)
  else:
   V=curve.fac(H[:j]+H[j+1:4]);vc=curve.ev(V,c);a=uc*M(3,curve.mul(E,V))-w*ast*vc;d=uc*psi(V)-w*ds*vc;r4=-vc*M(4,curve.mul([-c,e],V))
  W=curve.ev(B,h)*a+curve.ev(E,h)*d;l=I-h;ll=curve.ev(L(2),l);h3=ll*curve.ev(S,h)*a-curve.ev(l3,l)*W;h4=ll*curve.ev(E,h)*curve.ev(S,h)*r4-curve.ev(L(4),l)*W;out.append([h3,l*h3,h4,-curve.ev(L(4),h)*W])
 return [det([out[j]for j in ix])for ix in combinations(range(5),4)]
def gram(q,u,z,t,pi,cs,K,p):
 import physical
 I=7*q;e=K(1);g=curve.head(q,u,I,z,K,lambda a:e/a);g['Fc_num']=curve.ev(curve.fac(g['old'][:4]),3*q)
 o=K(0);old=g['old'];S=[t,-g['Y'],g['D']];E=[pi,cs,e]
 assert all(a!=b for a,b in combinations(old,2)) and all(v!=o for v in (g['Fc_num'],g['sc'],g['D'],cs*cs-4*pi))
 assert all(curve.ev(E,h)!=o and curve.ev(S,h)!=o for h in old)
 # The shared symmetric quadratic quotient forces every further divisor (r-s, S(r), R3(r))
 # to have nonzero norm, even when the fourth sites are not in the base residue field.
 fn=types.FunctionType(physical.gram.__code__,dict(physical.gram.__globals__,hull=lambda *a:(None,g)))
 return fn(p,int(q.polynomial()[0]),K,z,t,pi,cs)
