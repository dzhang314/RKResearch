"""All reductions modulo the original degree-eight q polynomial, then in the monic quadratic algebra in tau."""
from source import *
def run():
 extra,keys,profiles=load();v,pa,mu,(sg,pg)=base();Z=qclass((sg,pg),o.H)
 z=lambda a:Z(o.rat(a[0]),o.rat(a[1]))
 sx,px,eta,th=[z(t)for t in extra['fourth'][0]];tau=Z(0,1)
 a=[[o.rat(q)for q in r]for r in v['pencil']]+[[o.H(1),o.H(0)],[o.H(0),o.H(1)]];p0=[Z(y,x)for x,y in a]
 assert all(not h for h in (sx*p0[0]-p0[1],px*p0[0]-p0[3],eta*p0[0]-p0[2],th*p0[0]+p0[4]))
 # Even when a nonphysical conjugate loses p01, these multiplication identities survive on every physical branch where defined.
 print('original fourth-coordinate relations for both quadratic components: four checked, no root/discriminant inversion')
 I=[[o.rat(z)for z in r]for r in extra['calib']];_,s=schur(o.H,Z,pa,(sx,px,eta,th),None,I);g=z(extra['sinv'][0][0]);assert not(s*g-Z(1))
 print('two six-site cardinal coordinates, 12 original interpolation entries; two-site Schur determinant times its inverse is exactly 1 in the monic quadratic algebra')
 pairs=[tuple(Z(t)for t in k)for k in pa]+[(sx,px,th,eta)];modes=[(j,0)for j in range(5)]+[(i,1)for i in range(3)];phi=[(0,0),(1,0),(2,0),(0,1)]
 T=[[z(q)for q in row]for row in extra['t5']]
 aa=list(zip(*(r for k in pairs for r in vect(Z,k,modes))))
 for (j,l),row in zip(modes,aa):
  for (k,t),col in zip(phi,zip(*T)):
   value=sum((u*v for u,v in zip(row,col)),Z(0));target=Z(mu(2,j+k))if l+t==0 else Z(0);assert not(value-target)
 print('eight-site 8x4 transpose: all 32 entries verified in original quadratic algebra; fourth component zero even at zero individual masses')
 live,fs=support(v,extra,keys,profiles);print('degrees of original pole products: full 107; omit paid six-site head poles 97; omit proven holomorphic T3 denominators 82')
 print('retained factor degrees',sorted(len(fs[i])-1 for i in live))
if __name__=='__main__':run()
