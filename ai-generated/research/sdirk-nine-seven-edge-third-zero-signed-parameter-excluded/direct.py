"""Independent tau-oriented projective solver plus literal early taps in the splitting field of both site pairs."""
from pathlib import Path
import json,importlib.util
from itertools import combinations
from functools import reduce
from flint import nmod_poly as P,fmpz_mod_poly_ctx as PC,fq_default_ctx as FC,fq_default_poly_ctx as QC
base=Path(__file__).resolve().parent.parent
sp=importlib.util.spec_from_file_location('previous_literal_fourth',base/'sdirk-nine-seven-edge-third-fifth-matched-third-excluded/direct.py');l=importlib.util.module_from_spec(sp);sp.loader.exec_module(l);old,L=l.old,l.L
def det3(a,b,c):return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
def three(f,rank):
 if rank==2:
  for i,j in combinations(range(len(f)),2):
   a,b=f[i],f[j];v=[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]]
   if any(x!=0 for x in v):assert all(sum(x*y for x,y in zip(v,t))==0 for t in f);return v
 return any(det3(*a)!=0 for a in combinations(f,3))
def replay(p,qv,t):
 mod=P(t['f'],p);K=FC(modulus=PC(p)(t['f']),fq_type='FQ_NMOD');pk=QC(K);z=K(list(map(int,P([0,1],p)%mod)));m=L.Model(K,p,qv);s0,pi,tau=map(K,(t['s'],t['v'],t['tau']))
 # Obtain the independent fifth sum from the literal first-six-row null feature, not the signed matrix.
 o=m.old(z);U=L.fac(o[:4]);Usc=m.mu(4,U)/m.mm[7][0];c=o[-1];C3=m.L[3];n0=m.mu(3,L.mul([-c,m.one],C3));n1=m.mu(3,[m.zero]+L.mul([-c,m.one],C3));v0=-m.mu(3,U)+Usc*m.mu(3,C3);v1=-m.mu(3,[m.zero]+U)+Usc*m.mu(3,[m.zero]+C3);a=4*m.q;j=(a*v0-v1)/(a*n0-n1);k=(v0-j*n0)/m.mm[7][0];ex=[m.zero]*5
 for f in (U,L.mul([-Usc-j*c,j],C3),[k*x for x in m.L[4]]):
  for i,h in enumerate(f):ex[i]+=h
 D,Y=m.mu(2,[m.zero]+ex),m.mu(2,[m.zero,m.zero]+ex)
 s5,pi5=Y/D,tau/D;split={'s':t['s'],'v':t['v'],'f':t['f']}
 if pk([pi,-s0,K(1)]).roots()and not pk([pi5,-s5,K(1)]).roots():split.update(s=list(map(int,s5.polynomial())),v=list(map(int,pi5.polynomial())))
 F,z,_,_,deg=l.fields(p,split);fe=lambda v:L.ev(v,z);m=L.Model(F,p,qv);pol=QC(F);roots=lambda s,p:[v for v,k in pol([p,-s,F(1)]).roots()]
 rs=roots(fe(t['s']),fe(t['v']));es=roots(fe(list(map(int,s5.polynomial()))),fe(list(map(int,pi5.polynomial()))));assert len(rs)==len(es)==2
 tau=fe(t['tau']);want=fe(t['unit'])
 for r,s in (rs,rs[::-1]):
  hd=old.prefix(m,z,r,s);hs,w,fs,_,_,D,Y=hd;W,_=old.reads(m,hd,tau);S=[tau,-Y,D];row2=[co/L.ev(S,o)for co,o in zip(W,hs)];o=m.old(z);r4=m.card(4,o);M0=m.mm[2][0]-sum(row2);M1=m.mm[2][1]-sum(v*h for v,h in zip(row2,hs));n0=m.mu(2,m.L[3])-sum(v*f for v,f in zip(row2,fs));n1=m.mu(2,[m.zero]+m.L[3])-sum(v*f*h for v,f,h in zip(row2,fs,hs));Q=m.mu(2,L.mul(m.L[3],m.L[3]))-sum(v*f*f for v,f in zip(row2,fs));mat=[]
  for i in (0,1,2,4):
   h=o[i];ll=m.I-h;b=row2[i]/L.ev(m.L[2],ll);md=(3*w[i]-(ll-4)*row2[i]+2*ll*b)/4;mat.append([md,ll*md,r4[i]-L.ev(m.L[4],ll)*b,-L.ev(m.L[4],h)*b])
  qr=L.det(mat)
  for e,f in (es,es[::-1]):
   me=(M1-f*M0)/(e-f);mf=M0-me;ve=(n1-f*n0)/(e-f);vf=n0-ve
   # Polynomial form of the true signed squared residual, with no division by me or mf.
   gr=(e-f)**2*(me*mf*Q-mf*ve**2-me*vf**2)
   assert (gr==want and qr==0)if t['kind']=='tail-gram'else(qr==want and gr==0)
 return deg
def run():
 root=Path(__file__).resolve().parent;j=json.loads((root/'joint.json').read_text());d=json.loads((root/'projection.json').read_text())
 for ps,c in sorted(j.items(),key=lambda a:int(a[0])):
  p=int(ps);q=c['q'];report=[]
  for t in c['parts']:
   f=P(t['f'],p);K=FC(modulus=PC(p)(t['f']),fq_type='FQ_NMOD');pol=QC(K);X=pol.gen();fe=lambda a:K(list(map(int,P(a,p)%f)));om=t['et'];mat=[[fe(b)if om is None else fe(a)+K(om)*fe(b)for a,b in row]for row in d[ps]['mat']];m=[[pol([row[k]])+X*pol([row[3+k]])for k in range(3)]for row in mat];gs=[det3(*v)for v in combinations(m,3)];g=reduce(lambda a,b:a.gcd(b),gs);assert three([v[3:]for v in mat],3)
   if t['kind']=='empty-line':assert g.is_one();continue
   tau=K(t['tau']);assert g.degree()==1 and g(tau)==0;v=three([[x(tau)for x in row]for row in m],2);assert v[1]==v[0]*K(t['v'])and v[2]==-v[0]*K(t['s']);de=replay(p,q,t);report.append((f.degree(),de,t['kind']))
  print('all projective tau sections directly contracted, including tau infinity. Literal physical two-pair readings at every other component',p,report)
if __name__=='__main__':run()
