"""Complete marked-field places, eight canonical cardinals, and a division-free two-site Gram obstruction."""
from pathlib import Path
import importlib.util,contextlib,io
from flint import nmod_mat as MM,nmod_poly as PP
spec=importlib.util.spec_from_file_location('cubic_literal',Path(__file__).resolve().parent.parent/'sdirk-nine-seven-edge-zero-beta-signed-three-cubic-heads/direct.py')
head=importlib.util.module_from_spec(spec);spec.loader.exec_module(head)
def run(p,q,z,sw):
 with contextlib.redirect_stdout(io.StringIO()):hs,N,r3,F,lag,fit=head.read(p,q,z,sw)
 X=PP([0,1],p);M=lambda rows:MM(rows,p);T=(7*q+2)%p;inv=lambda n:pow(int(n)%p,-1,p);e=5*q%p
 assert len(set(hs))==8 # distinct prior true sites
 f3,f4=F[3],F[4]
 models=[X**j for j in range(5)]+[PP(lag(3),p),X*PP(lag(3),p),PP(lag(4),p),PP([],p)]
 mu=lambda f:fit(2,list(map(int,f)))
 E=M([[pow(h,j,p)for j in range(5)]+[f3[i],h*f3[i]%p,f4[i],inv(2)if i==0 else 0]for i,h in enumerate(hs)])
 # use the exact named minor, not any numerical cutoff for rank
 M8=lambda ii:M([[int(E[i,j])for j in ii]for i in range(8)])
 ix=next(j for j in range(9)if M8([k for k in range(9)if k!=j]).det());I=[j for j in range(9)if j!=ix];A=M8(I);det=int(A.det());assert det
 ker=[0]*9;ker[ix]=1
 for j,k in zip(I,(-A.inv()*M([[int(E[i,ix])]for i in range(8)])).entries()):ker[j]=int(k)
 K=sum((c*f for c,f in zip(ker,models)),PP([],p));assert not any((E*M([[v]for v in ker])).entries())
 d=mu((X-e)*K);v=mu(X*(X-e)*K);assert d;y=v*inv(d)%p;assert y!=e
 PQ=(X-e)*(X-y);gaps=[int(PQ(h))for h in hs];assert all(gaps)
 w=M([[mu(PQ*models[i])for i in I]])*A.inv();r=[int(t)*inv(v)%p for t,v in zip(w.entries(),gaps)]
 sm=lambda b,j:(mu(X**j*b[0])-sum(a*pow(h,j,p)*t for a,h,t in zip(r,hs,b[1])))%p
 m=[sm((models[0],[1]*8),j)for j in range(3)];n=[sm((models[5],f3),j)for j in range(2)]
 f=sm((models[5]**2,[g*g%p for g in f3]),0);G=(m[0]*m[2]-m[1]*m[1])%p
 S=(G*f-m[2]*n[0]**2+2*m[1]*n[0]*n[1]-m[0]*n[1]**2)%p;assert S and not any((mu(X**j*PQ)-sum(v*pow(h,j,p)*int(PQ(h))for v,h in zip(r,hs)))%p for j in range(5))
 print('field place',p,q,z,'first donors',hs[1:3],'omitted feature',ix,'8-row unit',det,'slope',d,'y,e',y,e,'old Q gaps',gaps)
 print('two-site ordinary moments',m,n,f,'Gram residual',S)
 return (p,m,n,f,S)
if __name__=='__main__':
 for p,q,z in ((263,108,209),(457,314,102)):
  for sw in (False,True):run(p,q,z,sw)
