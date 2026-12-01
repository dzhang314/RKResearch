"""True midpoint proportionality after removing the common physical root, rooted clock norm and physical fourth adjugates."""
from half import *
import literal_fourth as lt
def shapes():
 c=lt.ld.qco(g,u,v);f=sy(cut(c[0]*c[3]-c[1]*c[2]));side=[]
 for s,rev in((u,False),(v,True)):
  b=1+2*s-s*s;k=4*s-b*(2-s);j=4*s**3-12*s*s+3*s+2;den=k*b*j;y=[(i*s if not rev else -i*s)for i in range(3)];leg=lambda y:70*(1+y)**4-280*(1+y)**3+360*(1+y)**2-160*(1+y)+16;z=[den,k*b*b*j,-b*b*j*j];iz=[den,k*j,-k*k];d=[];p=[]
  for m in(1,2):
   a=[(-y[(i+1)%3]-y[(i+2)%3]if m==1 else 1)*(1,-2,1)[i]for i in range(3)];d.append(sum(aa*t for aa,t in zip(a,z)));p.append(sum(aa*t*leg(vv)for aa,t,vv in zip(a,iz,y)))
  side.append((p,d,2*s*s*den))
 (p,d0,h),(pr,dr,k)=side;A=[h*a-6*k*b for a,b in zip(pr,d0)];B=[k*a-6*h*b for a,b in zip(p,dr)]
 return f,sy(cut(A[0]*B[1]-A[1]*B[0]))
def main():
 f,h=shapes();assert max(sum(k)for k in f.to_dict())==18 and max(sum(k)for k in h.to_dict())==8
 def at(q,x):
  b=q.to_dict();return Z([sum(c*x**i for(i,k),c in b.items()if k==j)for j in range(q.degrees()[1]+1)])
 z=pos(S.interpolate([S.syl(at(f,x),at(h,x),18,8) for x in range(2,147)],2));r=json.loads((D/'controls.json').read_text());assert list(map(int,z))==r['L'];print('independent midpoint-contact linear cofactors and literal original clock pencil; 145 complete exact sections determine the full degree-144 norm',flush=True)
 for p,ss,pi,z0 in r['places']:
  assert sigma(p,ss,z,f,h)==pi;K,R,u,v,g0=root(p,ss,pi);w=lt.phys(K,g0.a,K(ss),K(pi));assert not w.is_zero();print('literal fourth-row adjugates and independent clock-wedge quadratic norm',p,int(w),'unit on both ordered lifts',flush=True)
if __name__=='__main__':main()
