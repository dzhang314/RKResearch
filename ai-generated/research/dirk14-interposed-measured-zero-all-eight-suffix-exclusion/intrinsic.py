from init import *
from intereight import *
def primitive_symbols(rough):
 xs=[Z]+list(rough)+[v];gv=[Z]+[pb(t)/nz(qb(t))for t in rough]+[Z];H=prod((X-t for t in rough),start=P([O]));ks=[X**i for i in range(6)]+[P([])]*3;ls=[P([])]*6+[X**i for i in range(3)];R=[[pk(t)+z*lk(t)for t,z in zip(xs,gv)]for pk,lk in zip(ks,ls)]
 from itertools import combinations
 ix=next(ids for ids in combinations(range(9),len(xs))if 0 not in M([R[i]for i in ids]).det());hm=M([R[i]for i in ix]);jfree=[j for j in range(9)if j not in ix]
 def sym(p,l):
  co=sole(hm.transpose(),[-(p(t)+z*l(t))for t,z in zip(xs,gv)]);pk=p+sum((ks[i]*a for i,a in zip(ix,co)),P([]));lk=l+sum((ls[i]*a for i,a in zip(ix,co)),P([]));f,r=divmod(qb*pk+pb*lk,H);[zero(t)for t in r.coeffs()];return pk,f
 def en(j):
  ip=ipt(rough,[t**j*qb(t)/nz(pb(t))for t in rough]);e,r=divmod(X**j*qb-pb*ip,H);[zero(t)for t in r.coeffs()];return e
 ee=[en(i)for i in range(9)]
 def target(pk):return sum((r/(i+1)*(qb[0]*ee[i+1]+qb[1]*ee[i+2])for i,r in enumerate(pk.coeffs())),P([]))
 return [(f,target(pk))for j in jfree for pk,f in [sym(ks[j],ls[j])]]
def check(sw,us):
 w=eighth(sw)[0][-1];f0,f1=primitive_symbols(hs+[w]);G=f0[0]*f1[1]-f1[0]*f0[1];nz(G[4])
 N=(1-n)/d;T=[N**(j+3)*(v/((j+2)*(j+3))-N/((j+3)*(j+4)))for j in range(4)];ms=[Z,-K(w)/nz(pb(w))]
 for j in range(1,6):ms.append(w*ms[-1]+mu[j])
 U=[ms[j+3]-(v+N)*ms[j+2]+v*N*ms[j+1]for j in range(4)];m5=nz(T[0]*U[1]-T[1]*U[0])
 rr=[rt(G,z)for z in us];print('intrinsic sixth quartic leading',G[4].str(6),'five-site n moment veto',m5.str(8),'roots',[t.str(9)for t in rr]);return rr
if __name__=='__main__':
 nz(gate[4]);print('five-site physical gate leading',gate[4].str(9))
 for sw,uu in (('.05773189',['.1091033','.20277557','.83844305','.99195203']),('.84108462',['.05831439','.06017672','.37398325','.94123394'])):check(sw,uu)
