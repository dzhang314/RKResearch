"""The individually repeated fourth/fifth stage has a free mass split; use its genuine squared path and independent signed rank."""
from marked_fourth import *
from flint import nmod_poly as P,fmpz_mod_poly_ctx as PC,fq_default_ctx as FC
from hashlib import sha256
from itertools import combinations,permutations
import json
def det(M):
 return sum(((-1)**sum(s[i]>s[j]for j in range(4)for i in range(j))*M[0][s[0]]*M[1][s[1]]*M[2][s[2]]*M[3][s[3]]for s in permutations(range(4))),0)
def compute(p,qv,K,r,s,z):
 o,i=K(0),K(1);q=K(qv);u=K(min(int(y)for y,e in P([-1,-2,1],p).roots()));g=hull(q,u,z,K,lambda x:i/x)[1];m,L,old,D,Y=g['m'],g['L'],g['old'],g['D'],g['Y'];I=g['I'];c=old[-1];Fc=g['Fc_num']/g['sc'];e=Y/D-r;E=fac([r,s]);tau=r*(Y-D*r);B,S=g['B'](tau),[tau,-Y,D];L3=L(3)
 pts=old+[r,s,e];assert all(x!=y for x,y in combinations(pts,2))and r!=4*q and s!=4*q and ev(B,r)==0
 def psi(f):return m(2,mul(S,f))-m(3,mul(B,f))
 dc=psi(L3)/Fc;ac=m(3,mul(E,L3))/Fc;w=[];w2=[]
 for j,t in enumerate(old):
  if j==4:aa,dd=ac,dc
  else:
   v=fac(old[:j]+old[j+1:4]);aa=(m(3,mul(E,v))-ac*ev(v,c))/ev(v,t);dd=(psi(v)-dc*ev(v,c))/ev(v,t)
  ww=aa/ev(E,t);w.append(ww);w2.append((ev(B,t)*ww+dd)/ev(S,t))
 m0=m(3,[i])-sum(w);m1=m(3,[o,i])-sum(t*v for t,v in zip(old,w));n0=m(3,L3)-Fc*w[-1];n1=m(3,[o]+L3)-c*Fc*w[-1];wr=(m1-s*m0)/(r-s);ws=m0-wr;nr=(n1-s*n0)/(r-s);ns=n0-nr
 assert wr!=0 and ws!=0;Fr=nr/wr;Fs=ns/ws;healthy=[(t,v,b,Fc if j==4 else o)for j,(t,v,b)in enumerate(zip(old,w,w2))]+[(s,ws,ev(B,s)*ws/ev(S,s),Fs)]
 def res(j,p,f):return m(2,[o]*j+p)-sum((t**j*b*f(F)for t,a,b,F in healthy),o)
 m0,m1=res(0,[i],lambda v:i),res(1,[i],lambda v:i);p0,p1=res(0,L3,lambda v:v),res(1,L3,lambda v:v);Q=res(0,mul(L3,L3),lambda v:v*v)
 mh=(m1-e*m0)/(r-e);me=m0-mh;ph=(p1-e*p0)/(r-e);pe=p0-ph;assert me!=0;kap=ph-mh*Fr;G0=Q-pe**2/me-2*Fr*ph+Fr**2*mh;G1=-kap**2
 def row(t,w3,w2,F):
  l=I-t;g=F-ev(L3,t);y=ev(L(2),l);A=(2*l-(l-4)*y)*w2+3*y*w3;return[A,l*A,4*l*w2*g,((l-4)*w2-3*w3)*g]
 rs=[row(*x)for x in healthy];r0=row(r,o,i,Fr);r1=[a-b for a,b in zip(row(r,o,i,Fr+kap),r0)]
 for ix in combinations(range(6),3):
  d0=det([rs[j]for j in ix]+[r0]);d1=det([rs[j]for j in ix]+[r1]);v=d1*G0-d0*G1
  if v!=0:return dict(ix=ix,unit=list(map(int,v.polynomial())))
 raise AssertionError('both true equations survive')
def run(emit):
 f=Path(__file__).resolve().parent;j=json.loads((f/'projection.json').read_text());out={}
 for ps,d in sorted(j.items(),key=lambda a:int(a[0])):
  p=int(ps);qv=d['q'];ts=[]
  for t in d['parts']:
   f0=P(t['f'],p);K=FC(modulus=PC(p)(t['f']),fq_type='FQ_NMOD');r=K(list(map(int,P([0,1],p)%f0)));ts.append(dict(**t,**compute(p,qv,K,r,K(t['s']),K(t['z']))))
  print('complete original rank/square veto, signed beta and split reciprocal unrestricted, full degrees',p,[len(t['f'])-1 for t in ts]);out[ps]=dict(q=qv,parts=ts)
 st=json.dumps(out,sort_keys=True,separators=(',',':'))+'\n';print('full square/individual-mass evidence',sha256(st.encode()).hexdigest())
 if emit:(f/'square.json').write_text(st)
 else:assert (f/'square.json').read_text()==st
if __name__=='__main__':run('--emit'in sys.argv)
