"""Literal ten-row taps in the true smallest splitting field; reconstruct rather than infer both fifth F3 readings."""
from pathlib import Path
import json,importlib.util
from flint import nmod_mpoly_ctx as MC,nmod_poly as P,fmpz_mod_poly_ctx as PC,fq_default_ctx as FC,fq_default_poly_ctx as QC
from hashlib import sha256
from itertools import combinations
parent=Path(__file__).resolve().parent.parent/'sdirk-nine-seven-edge-third-double-fifth-matches-excluded'
sp=importlib.util.spec_from_file_location('literal_eight_row',parent/'direct.py');old=importlib.util.module_from_spec(sp);sp.loader.exec_module(old);L=old.m0
def fields(p,t):
 f=P(t['f'],p);n=f.degree();F=FC(modulus=PC(p)(t['f']),fq_type='FQ_NMOD');q=QC(F);z=F(list(map(int,P([0,1],p)%f)));s,v=F(t['s']),F(t['v']);roots=q([v,-s,F(1)]).roots()
 if roots:assert len(roots)==2;return F,z,roots[0][0],roots[1][0],n
 # Build an explicit irreducible absolute polynomial for b=r+hz at a cyclic
 # separating shift. Then recover z as the unique simultaneous root in this field.
 C=MC.get(('z','b'),p);X,B=C.gens();az=lambda cf:sum((int(k)*X**j for j,k in enumerate(cf)),C.constant(0));F0=az(f);s0=az(t['s']);v0=az(t['v'])
 for j in range(2*n*n+1):
  Q=(B-j*X)**2-s0*(B-j*X)+v0;rr=F0.resultant(Q,'z');pp=rr.to_dict();D=P([int(pp.get((0,i),0))for i in range(rr.degrees()[1]+1)],p)
  if D.degree()!=2*n or not (len(D.factor()[1])==1 and D.factor()[1][0][0].degree()==2*n):continue
  K=FC(modulus=PC(p)(list(map(int,D))),fq_type='FQ_NMOD');pp=QC(K);x=pp.gen();a=K(list(map(int,P([0,1],p)%D)));R=pp([a])-j*x;zz=pp([K(int(k))for k in f]).gcd(R**2-pp([K(k)for k in t['s']])*R+pp([K(k)for k in t['v']]))
  assert zz.degree()==1;z=-zz[0]/zz[1];r=a-j*z;s=L.ev(t['s'],z)-r;assert r*s==L.ev(t['v'],z);return K,z,r,s,2*n
 raise AssertionError('no primitive split')
def true_heads(m,z,r,s):
 q=m.q;O=m.zero;one=m.one;c=3*q;o=m.old(z);u,v,t,z,c=o;hd=old.prefix(m,z,r,s);hs,w,f3,cols,mods,D,Y=hd;e=Y/D-c;tau=D*c*e;W,_=old.reads(m,hd,tau);assert W[4]==0;S=[tau,-Y,D]
 R4=[O]+m.card(4,o);R5=[O]+m.card(5,o[:3])+[O,O];R3=[O]+w;Fc=m.mm[7][0]/R4[-1];H=[O]+hs;N=[[O]*10 for _ in range(10)];N[1][0]=u;N[2][0]=v;L2=lambda h:(h*h-2*h-1)/2
 for i in(3,4,5):
  h=H[i];d=Fc/L2(t)if i==5 else O;N[i][:3]=L.elim([[one]*3,[O,u,v],[O,u*u,v*v]],[h-d,L2(h)-d*t,(d*L2(t)+h*L2(h))/2-d*t*t]);N[i][3]=d
 for k in range(6):
  d=R4[k]-sum(R3[j]*N[j][k]for j in range(6));b=((m.I+3*H[k])*R4[k]-R5[k])/4-sum(H[j]*R3[j]*N[j][k]for j in range(6));N[6][k]=(s*d-b)/((s-r)*R3[6]);N[7][k]=(b-r*d)/((s-r)*R3[7])
 assert [sum(N[i])for i in range(8)]==H;others=[k for k in range(7)if k!=4];w2={k:W[k]/L.ev(S,hs[k])for k in others};m0=m.mm[2][0]-sum(w2.values());m1=m.mm[2][1]-sum(hs[k]*w2[k]for k in others);mh=(m1-e*m0)/(c-e);me=m0-mh;assert me!=0
 def evalsplit(x):
  w2[4]=mh-one/x;R2=[O]+[w2[k]for k in range(7)]+[one/x,me];H2=H+[c,e];R4l=R4+[O,O]
  for k in range(8):
   d=R3[k]-sum(R2[j]*N[j][k]for j in range(8));b=((m.I+2*H[k])*R3[k]-R4l[k])/3-sum(H[j]*R2[j]*N[j][k]for j in range(8));N[8][k]=(e*d-b)/((e-c)*R2[8]);N[9][k]=(b-c*d)/((e-c)*R2[9])
  assert list(map(sum,N))==H2;f=[one]*10
  for j in range(3):f=[L.dot(row,f)for row in N]
  assert f[1:8]==f3
  gram=m.mu(2,L.mul(m.L[3],m.L[3]))-sum(v*g*g for v,g in zip(R2,f));rows=[]
  for j in [1,2,3,4,6,7,8]:
   h=H2[j];l=m.I-h;lp=L.ev(m.L[2],l);v=R2[j];rw=R3[j] if j<8 else O;g=f[j]-L.ev(m.L[3],h);A=(2*l-(l-4)*lp)*v+3*lp*rw;rr=[A,l*A,4*l*v*g,((l-4)*v-3*rw)*g];rows.append([a/R2[8]for a in rr]if j==8 else rr)
  return gram,rows
 return evalsplit
def run():
 src=json.loads(Path(__file__).resolve().with_name('square.json').read_text())
 for ps,l in sorted(src.items(),key=lambda a:int(a[0])):
  p=int(ps);q=l['q'];extent=0;sha=sha256()
  for t in l['parts']:
   F,z,r,s,d=fields(p,t);m=L.Model(F,p,q);rr=[]
   for a,b in ((r,s),(s,r)):
    trial=true_heads(m,z,a,b);G=[];D=[]
    for n in (1,2,3):
     g,rows=trial(F(n));G.append(g);D.append(L.det([rows[k]for k in t['ix']]+[rows[-1]]))
    assert D[0]+D[2]==2*D[1] and G[0]+G[2]==2*G[1];rr.append(D[1]*G[0]-D[0]*G[1])
   expected=L.ev(t['unit'],z);assert rr[0]*rr[1]==expected and expected!=0;extent+=len(t['f'])-1;sha.update(str(t['unit']).encode());print('literal ten-row proof',p,'base/split degrees',len(t['f'])-1,d,'both fourth assignments; no raw split reduction')
  print('complete literal marked third five-split degree',p,extent,sha.hexdigest())
if __name__=='__main__':run()
