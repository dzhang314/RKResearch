from intrinsic import *
def minv(M0):
 for j in range(len(M0)):
  ix=[k for k in range(len(M0))if k!=j];hm=M([M0[i]for i in ix])
  if 0 not in hm.det():return ix,j,hm
def gates(sw,su,prt=False):
 xs,gg,row=eighth(sw);ks=sc[:7]+[X**5,P([])];ls=mk[:7]+[P([]),X**2];cg=primitive_symbols(hs+[xs[-1]]);sg=cg[0][0]*cg[1][1]-cg[1][0]*cg[0][1];u6=rt(sg,su);XX=xs+[u6];gv=gg+[pb(u6)/nz(qb(u6))];rs=[t for t,z in zip(XX,gv)if 0 not in z];H=hull=prod((X-t for t in rs),start=P([O]))
 V=[[p(t)+z*q(t)for t,z in zip(XX,gv)]for p,q in zip(ks,ls)];ix,j,hm=minv(V)
 def sub(p,l):
  return sole(hm.transpose(),[-(p(t)+z*l(t))for t,z in zip(XX,gv)])
 def sym(p,l):
  co=sub(p,l);pk=p+sum((ks[i]*a for i,a in zip(ix,co)),P([]));lk=l+sum((ls[i]*a for i,a in zip(ix,co)),P([]));qq,rem=divmod(qb*pk+pb*lk,H)
  for z in rem.coeffs():zero(z)
  return pk,qq
 # E_k=P_b(t)M^7_k obtained by exact polynomial division of the cardinal expression.
 def en(k):
  coeff=ipt(rs,[z**k*qb(z)/nz(pb(z))for z in rs])
  rr,rem=divmod(X**k*qb-pb*coeff,H)
  for t in rem.coeffs():zero(t)
  return rr
 ee=[en(i)for i in range(9)]
 def target(p):
  return sum((ci/(i+1)*(qb[0]*ee[i+1]+qb[1]*ee[i+2])for i,ci in enumerate(p.coeffs())),P([]))
 pk,f0=sym(ks[j],ls[j]);nz(f0[0]);E0=target(pk);ge=[];lead=[]
 for p,l in ((X**6,P([])),(P([]),X**3)):
  pk,f1=sym(p,l);E1=target(pk);ge.append(f0*E1-f1*E0);lead.append(f1[1])
 # Each polynomial has proven degree at most four, including cases where a leading coefficient cancels.
 G0,G1=ge;DD=lead[1]*G0-lead[0]*G1;res=k.syres(G0,DD,4,3);nz(res)
 if prt:
  print('fifth, sixth and quartic resultant',xs[-1].str(9),u6.str(9),res.str(8),'mixed cubic leading',DD[3].str(7))
 return ge,res
if __name__=='__main__':
 from exhaust import exhaustion
 from degree import degree_certificate
 from localization import eliminate
 print('symbolic degree-five coefficient, quotient',degree_certificate())
 exhaustion()
 for s0,ns in (('.05773189',['.1091033','.20277557','.83844305','.99195203']),('.84108462',['.05831439','.06017672','.37398325','.94123394'])):
  check(s0,ns)
  print('six-site n moment forced and failed:',*[q.str(8)for q in eliminate(s0)[2:]])
  for nn in ns:gates(s0,nn,True)
