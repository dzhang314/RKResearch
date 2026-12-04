from qrepair import *
def run():
 H=repaired();H0=H['h0'];p=H0['p'];d=H0['d'];c,b,g,f,h,v,a=map(H.get,('c','b','g','f','h','v','a'));print('cleared square, normalized fourth mark, first measured clock',p['z'].str(15),p['e'].str(15));print('normalized fourth/first-measured nonzero ratios',(p['E4']/p['Es']).str(13),(p['F4']/p['Fs']).str(13),(d['V4']/d['S0']).str(13));print('two-dimensional root displacement, derivative bound, Jacobian',*[q.str(9)for q in H0['gc']])
 canon=P(hull(H['nm'][1:]+H['vs']));ww=H['W'];sq=dot(b,[z*z for z in v]);meas=sum((1/(ww[i]*canon.derivative()(t)**2)for i,t in enumerate(H['nm'][1:]+H['vs'],1)),Z);check([sq*d['pc'][-1]**2-meas],'1e-65');nz(sq);print('actual new signed square',sq.str(13),'canonical scalar normalization',meas.str(13))
 @lru_cache(None)
 def vec(t):
  r=[O]*20
  for q in t:r=[x*y for x,y in zip(r,child(q))]
  return r
 @lru_cache(None)
 def child(t):return [dot(row,vec(t))for row in a]
 count=0;err=Z
 for j in range(1,13):
  rr=[dot(b,vec(t))-O/fact(t)for t in tr(j)];check(rr,'1e-55');count+=len(rr);err=max(err,max(abs(q).upper()for q in rr))
 assert count==7813
 gt=tr(13);bad=[(i,q)for i,t in enumerate(gt)if 0 not in(q:=dot(b,vec(t))-O/fact(t))];assert len(bad)==6244
 print('all original conditions through order 12',count,'worst outward',err.str(10));print('strictly nonzero original size-13 residuals',len(bad),'first tree',gt[bad[0][0]],'first residual',bad[0][1].str(14));return H
if __name__=='__main__':run()
