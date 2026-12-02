"""Project the full six trilinears above every entire residue field; keep all projective limits."""
from system import *
from quartic import quartpair
from flint import fq_default_ctx as FC,fq_default_poly_ctx as QC,fmpz_mod_poly_ctx as PC
from hashlib import sha256
import json
JP=R/'sdirk-nine-seven-edge-third-zero-signed-parameter-excluded';sys.path.insert(0,str(JP));from joint import null
def main():
 D=json.loads((here/'projection.json').read_text());out={}
 for tag,box in sorted(D.items(),key=lambda z:int(z[0])):
  pv=int(tag);q0,u0=box['q'],box['u'];tests=[];ctx=MC.get(('s','p'),pv);cn=lambda v:ctx.constant(v%pv)
  full=[[ctx.from_dict({(i,j):v for i,j,v in h})for h in row]for row in box['mat']]
  raw=[dixon([full[i]for i in ids],cn).to_dict()for ids in combinations(range(6),4)]
  for f in box['parts']:
   mod=PP(f,pv);K=FC(modulus=PC(pv)(f),fq_type='FQ_NMOD');P=QC(K);s=K(list(map(int,PP([0,1],pv)%mod)));o,e=K(0),K(1);q,u=K(q0),K(u0);po=[e]
   for j in range(54):po.append(po[-1]*s)
   def fore(terms):
    z=[o]*(1+max((j for i,j,v in terms),default=-1))
    for i,j,v in terms:z[j]+=int(v)*po[i]
    return P(z)
   G=reduce(lambda a,b:a.gcd(b),(fore([(i,j,v)for(i,j),v in h.items()])for h in raw))
   assert G.degree()==1;p=-G[0]/G[1];A=[[fore(h)(p)for h in row]for row in box['mat']];M=[[P([row[j],row[j+1]])for j in (0,2,4,6)]for row in A]
   ms=[fastdet([M[i]for i in J])for J in combinations(range(6),4)];sg=[]
   for J in combinations(range(6),3):
    w=[(-1)**k*fastdet([[M[i][j]for j in range(4)if j!=k]for i in J])for k in range(4)]
    sg.append(w[0]*w[3]-w[1]*w[2])
   T=reduce(lambda a,b:a.gcd(b),ms+sg);assert T.degree()==1 and (any(z[4]!=o for z in ms)or any(z[6]!=o for z in sg));et=-T[0]/T[1]
   B=null([[h(et)for h in r]for r in M],K);assert len(B)==1;w=B[0];assert w[0]!=o and w[0]*w[3]==w[1]*w[2];r,tau=w[2]/w[0],w[1]/w[0]
   E=[7*q*r,-7*q-r,e];ob=quartpair(q,u,s,p,E,tau,K);assert all(v!=o for v in ob)
   pr=lambda v:list(map(int,v.polynomial()));tests.append(dict(f=f,prod=pr(p),eta=pr(et),r=pr(r),tau=pr(tau),unit=pr(ob[0])))
  ff=[len(t['f'])-1 for t in tests];assert sum(ff)==120
  print(pv,'all',sum(ff),'base degrees',ff,': common product linear, finite signed pencil and rank-three monic Segre ray, all five physical quartic minors nonzero');out[tag]=dict(q=q0,u=u0,parts=tests)
 st=json.dumps(out,sort_keys=True,separators=(',',':'))+'\n';print('complete joint coordinates and veto sha256',sha256(st.encode()).hexdigest());j=here/'joint.json'
 if '--emit'in sys.argv:j.write_text(st)
 else:assert j.read_text()==st
if __name__=='__main__':main()
