from full import *
def run():
 H=full();c,b,a,g,v=map(H.get,('c','b','a','g','v'));d=H['d'];p=H['p'];om,de=p['om'],p['de'];check([1-64*om+de*(176679360-8657288640*om)],'1e-110');w=H['W'][1:];tt=H['nm'][1:]+H['vs'];D=P(hull(tt));f0=sum((1/(ww*D.derivative()(x)**2)for ww,x in zip(w,tt)),Z);f1=sum((x/(ww*D.derivative()(x)**2)for ww,x in zip(w,tt)),Z);p0=dot(b,[z*z for z in v]);p1=dot(b,[t*z*z for t,z in zip(c,v)]);check([f0,p0,d['pc'][-1]**2*p0-f0,d['pc'][-1]**2*p1-f1],'1e-80');nz(p1);print('Jacobian for three genuine gates',H['h0']['gc'][2].str(13),'origin weight',om.str(14),'scalar degree-14 residual',de.str(14));print('actual clocked square',p1.str(14),'transferred canonical clocked square',f1.str(14))
 @lru_cache(None)
 def vv(t):
  q=[O]*20
  for u in t:q=[x*y for x,y in zip(q,ex(u))]
  return q
 @lru_cache(None)
 def ex(t):return [dot(row,vv(t))for row in a]
 er=Z;n=0
 for i in range(1,14):
  vals=[dot(b,vv(t))-O/fact(t)for t in tr(i)];check(vals,'1e-53');n+=len(vals);er=max(er,max(abs(z).upper()for z in vals))
 assert n==20299;gt=tr(14);bad=[(i,zz)for i,t in enumerate(gt)if 0 not in(zz:=dot(b,vv(t))-O/fact(t))];assert len(bad)==19361;print('original trees through order thirteen',n,'max outward',er.str(10));print('separated size-fourteen failures',len(bad),'first tree',gt[bad[0][0]],'first residual',bad[0][1].str(14));return H
if __name__=='__main__':run()
