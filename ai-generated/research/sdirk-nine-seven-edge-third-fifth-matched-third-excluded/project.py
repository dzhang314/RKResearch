"""Original coefficient-field global marked pencil and full simultaneous place transfer."""
from marked import *
from field import C,z,q,u,N,one,zero,coef,dg
from original import redtext
from flint import nmod_poly as P,nmod_mpoly_ctx as MC,fmpz_mod_poly_ctx as PC,fq_default_ctx as FC,fq_default_poly_ctx as XC
from hashlib import sha256
import json
PL=[(271,192),(1009,277)]
def run(emit=False):
 rr,g,bc,meta=total(C(q),C(u),z,C,lambda k:one/k);assert dg(bc[0])==dg(bc[1])==1 and dg(bc[0].gcd(bc[1]))==0
 ff,rs,ms=clear(rr,g,zero,one,dg,C.euclidean_divrem);assert rs==[['zc']]*4+[[]] and ms==[['zu','zv','zt'],[],['zu','zv'],['zu','zt'],['zv','zt']]
 dsp=[[dg(w)for w in m]for m in ff];assert dsp==[[d+i for i in range(5)]for d in [9,8,9,9,9]];print('original degree-one B(c),Ψ(L3) coprime, cleared fifth pencils and identical marked grade-eight vector',dsp,rs,ms)
 red=[[],[]];places=[];sha=sha256()
 for p,qp in PL:
  up=min(int(y)for y,e in P([-1,-2,1],p).roots());alpha=(qp+up)%p;dv=P([int(w.p)*pow(int(w.q),-1,p)%p for w in N],p);assert dv.degree()==16 and dv(alpha)==0 and dv.derivative()(alpha);places.append((p,alpha))
 for f in ff:
  v=[[],[]]
  for a in f:
   cp=[[],[]]
   for b in coef(a):
    t=repr(b);sha.update((t+'\n').encode());r=redtext(t,places)
    for vals,element in zip(cp,r):vals.append(element)
   for i in range(2):v[i].append(cp[i])
  for j in range(2):red[j].append(v[j])
 print('original exact coefficient digest',sha.hexdigest());j={};root=Path(__file__).resolve().parent
 for (p,qv),vals in zip(PL,red):
  ca=MC.get(('z','w'),p);A=[ca.from_dict({(k,n):int(t)for n,v in enumerate(m)for k,t in enumerate(v)if t})for m in vals];gg=None;degs=[];piv=[]
  for i,l in combinations(range(5),2):
   M=A[i].resultant(A[l],'w');dd=M.to_dict();R=P([int(dd.get((k,0),0))for k in range(M.degrees()[0]+1)],p);dc=4*(dsp[i][0]+dsp[l][0])+16
   assert R.degree()<=dc;degs.append(R.degree())
   if R.degree()==dc:piv.append([i,l])
   gg=R if gg is None else gg.gcd(R)
  assert [0,2]in piv and gg.degree()==50 and gg.gcd(gg.derivative()).is_one();parts=[]
  for f,e in gg.factor()[1]:
   K=FC(modulus=PC(p)(list(map(int,f))),fq_type='FQ_NMOD');pol=XC(K);m=[pol([K(list(map(int,P(a,p)%f)))for a in row])for row in vals];H=m[0]
   for mi in m[1:]:H=H.gcd(mi)
   assert e==1 and max(k.degree()for k in m)==4 and H.degree()==1;w=-H[0]/H[1];assert all(m0(w)==0 for m0 in m);parts.append(dict(f=list(map(int,f)),w=list(map(int,w.polynomial()))))
  parts.sort(key=lambda a:(len(a['f']),a['f']));j[str(p)]=dict(q=qv,raw=vals,degs=degs,parts=parts);print('degree-preserving original z pair (0,2) of degree 88, full true w quartic at every shared z',p,degs,[len(c['f'])-1 for c in parts])
 out=json.dumps(j,sort_keys=True,separators=(',',':'))+'\n';f=root/'projection.json'
 if emit:f.write_text(out)
 else:assert f.read_text()==out
if __name__=='__main__':run('--emit'in sys.argv)
