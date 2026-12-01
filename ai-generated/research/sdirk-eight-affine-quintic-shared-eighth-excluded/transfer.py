from original import *
from flint import nmod_poly
def mod(f,p,v0,u0):
 d={}
 for (i,j,n,s,k,t),z in f.to_dict().items():
  assert not any((i,n,s));d[j]=(d.get(j,0)+int(z.p)*pow(int(z.q),-1,p)*pow(u0,k,p)*pow(v0,t,p))%p
 return nmod_poly([d.get(i,0) for i in range(f.degrees()[1]+1)],p)
def test(data,p,v,u,st):
 a,b,cl,ck=(mod(f,p,v,u) for f in data);assert (a.degree(),b.degree(),cl.degree(),ck.degree())==((164 if st else 181),312,6,4);assert cl.gcd(ck)==1 and a.gcd(b)==1;print('genuine diagonal and literal head calibration coprime',p,v,u,st,a.degree(),b.degree(),flush=True);return a,b%a
if __name__=='__main__':
 for s in (True,False):
  data=cuts(s)
  for p in (20353,28921):
   for v,u in product([a for a in range(p) if 2*a*a%p==1],[b for b in range(p) if (4*b**3-12*b*b+3*b+2)%p==0]):test(data,p,v,u,s)
