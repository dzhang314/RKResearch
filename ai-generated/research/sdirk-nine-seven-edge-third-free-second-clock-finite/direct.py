"""Independently rebuild the 60x60 pencil from literal eighth-row taps and the quartic test on each candidate fourth pair."""
from pathlib import Path
from itertools import combinations
from flint import nmod_mat as M,nmod_poly as P,fmpz_mod_poly_ctx as PC,fq_default_ctx as FC
from hashlib import sha256
import json,importlib.util
base=Path(__file__).resolve().parent.parent
sp=importlib.util.spec_from_file_location('literal_field_and_rows',base/'sdirk-nine-seven-edge-third-fifth-matched-third-excluded/direct.py');l=importlib.util.module_from_spec(sp);sp.loader.exec_module(l);old,L=l.old,l.L
def products(xs):
 out=1
 for x in xs:out*=x
 return out
def sample(m,hd,r,s,tau):
 hs,w,F3,_,_,D,Y=hd;S=[tau,-Y,D];W,_=old.reads(m,hd,tau);c=hs[4];z=hs[3];U0=products(c-h for h in hs[:4]);rows=[]
 for h,v,f,we in zip(hs,w,F3,W):
  ell=m.I-h;ll=L.ev(m.L[2],ell);g=f-L.ev(m.L[3],h);s0=L.ev(S,h);vv=(2*ell-(ell-4)*ll)*we+3*ll*s0*v;rows.append([vv,ell*vv,4*ell*we*g,((ell-4)*we-3*s0*v)*g])
 first=[]
 for j,h in enumerate(hs[:5]):
  g4=U0 if j==4 else U0*products(h-hs[k]for k in range(4)if k!=j);v=(h-r)*(h-s)*g4
  if j<3:v/=z-c
  first.append([v*x for x in rows[j]])
 return first+[[sum(h*row[j]for h,row in zip(hs,rows))for j in range(4)]]
def coeffs(m,p):
 z=m.F(2);O=m.zero;I=m.one;ls=[];es=[]
 for a,b in combinations(range(3,18),2):
  r,s=m.F(a),m.F(b)
  if any(e in m.old(z)for e in(r,s)):continue
  ve=[I,r*s,-r-s]
  if es and M([[int(x.polynomial()[0])for x in e]for e in es+[ve]],p).rank()<=len(es):continue
  try:hd=old.prefix(m,z,r,s);sm=[sample(m,hd,r,s,tau)for tau in (O,I)]
  except (ValueError,ZeroDivisionError,AssertionError):continue
  es.append(ve);ls.append(sm)
  if len(es)==3:break
 assert len(es)==3
 vs=[[[L.elim(es,[ls[i][t][j][k]for i in range(3)])for k in range(4)]for j in range(6)]for t in range(2)];get=lambda a:int(a.polynomial()[0]);return [[[[get(x),get(y-x)]for x,y in zip(u,v)]for u,v in zip(s,t)]for s,t in zip(*vs)]
def fill(p,T):
 # Different index construction: vector-valued degree-four monomials as rows, multiplied cubics as columns.
 def mons(k):
  return sorted(set(tuple(x.count(i)for i in range(3))for x in __import__('itertools').combinations_with_replacement(range(3),k)))
 lo,hi=mons(3),mons(4);out=[]
 for t in(0,1):
  cells=[]
  for j in range(4):
   for x in hi:
    row=[]
    for i in range(6):
     for y in lo:
      d=[a-b for a,b in zip(x,y)];row.append(T[i][j][d.index(1)][t]if sorted(d)==[0,0,1]else 0)
    cells.append(row)
  out.append(M(cells,p))
 return out
def run():
 src=json.loads(Path(__file__).resolve().with_name('control.json').read_text())
 for ps,c in sorted(src.items(),key=lambda p:int(p[0])):
  p=int(ps);q=c['q'];K=FC(modulus=PC(p)([0,1]),fq_type='FQ_NMOD');m=L.Model(K,p,q);T=coeffs(m,p);assert T==c['F'];M0,N=fill(p,T);P0=P(c['D'],p);assert N.det()==c['dN']!=0 and all((M0+j*N).det()==N.det()*P0(j)for j in range(65));ls=[]
  for t in c['parts']:
   F,tau,r,s,dd=l.fields(p,t);m=L.Model(F,p,q);z=F(2);o=m.old(z);ct=o[-1];uc=products(ct-h for h in o[:4]);sc=m.mu(4,L.fac(o[:4]))/m.mm[7][0];beta=L.ev(t['beta'],tau);want=L.ev(t['unit'],tau)
   for r0,s0 in((r,s),(s,r)):
    hd=old.prefix(m,z,r0,s0);hs,w,f,_,_,D,Y=hd;S=[tau,-Y,D];W,_=old.reads(m,hd,tau);r4=m.card(4,o);mat=[];mult=m.one
    for i,h in enumerate(o):
     sp=L.ev(S,h);a=W[i]/sp;ell=m.I-h;l2=L.ev(m.L[2],ell);v=(2*ell-(ell-4)*l2)*a+3*l2*w[i];t0=4*ell*a+beta*((ell-4)*a-3*w[i]);gam=2*ell*(2*l2+beta);mat.append([v,ell*v,ell**2*v,gam*r4[i]-L.ev(m.L[4],ell)*t0,-L.ev(m.L[4],h)*t0]);go=uc if i==4 else uc*products(h-o[j]for j in range(4)if i!=j);fgap=z-ct if i<3 else sc if i==4 else m.one;mult*=go*(h-r0)*(h-s0)*sp/fgap
    assert mult*L.det(mat)==want and want!=0
   ls.append((len(t['f'])-1,dd))
  print('literal degree-three probe tensor, 65 fresh 60x60 scalar determinants, and both fourth orientations against every full homogeneous quartic veto',p,ls)
if __name__=='__main__':run()
