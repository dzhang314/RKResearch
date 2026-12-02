"""Literal seven-tap interpolation, a 24-dimensional multiplier matrix and a different projective pencil."""
from pathlib import Path
from itertools import combinations,product
from functools import reduce
import json,importlib.util
from flint import nmod_poly as PP,fq_default_ctx as FC,fq_default_poly_ctx as QC,fmpz_mod_poly_ctx as PC
here=Path(__file__).resolve().parent;sp=importlib.util.spec_from_file_location('previous_literal_rows',here.parent/'sdirk-nine-seven-edge-third-fifth-sink-match-excluded/direct.py');a=importlib.util.module_from_spec(sp);sp.loader.exec_module(a)
L=a.L;ev,fac,mul,elim,det=L.ev,L.fac,L.mul,L.elim,L.det;bts=list(product((0,1),repeat=3))
def phys(p,q,K,x,y,tau):
 M,H,r4,Fc,D,Y,_,_=a.physical(p,q,K,x,y);e,o=M.one,M.zero;c=H[-1];G=mul([-c,e],M.L[3]);S=[tau,-Y,D]
 B=elim([[M.mu(3,g),M.mu(3,[o]+g)]for g in (M.L[4],G)],[M.mu(2,mul(S,g))for g in (M.L[4],G)]);return M,H,r4,Fc,D,Y,S,B
def tensor(p,q,box):
 K=FC(p,1,fq_type='FQ_NMOD');starts=[];matrix=box['mat'];power=lambda t,h:sum((v*t[0]**i*t[1]**j for i,j,v in h),K(0))
 terms=[(i,n-i)for n in range(5)for i in range(n+1)];rects=0
 for xx,yy in [(x,y)for y in range(20,35)for x in range(2,18)]:
  if len(starts)==15:break
  x,y=K(xx),K(yy);s=x+y;p0=x*y;px=[s**i*p0**j for i,j in terms]
  if elim(starts+[px])<=len(starts):continue
  try:M,H,r4,Fc,D,Y,S,B=phys(p,q,K,x,y,K(-2))
  except (AssertionError,ValueError,ZeroDivisionError):continue
  c=H[-1];I=M.I;e,o=M.one,M.zero;uc=ev(fac(H[:4]),c);phi=(x-c)*(y-c);sc=[uc*ev(fac(H[:i]+H[i+1:4]),h)if i<4 else uc for i,h in enumerate(H)]
  if I in H:continue
  n=0
  for j in range(3,18):
   r=K(j)
   if r in H or r==I:continue
   E=fac([I,r]);shots=[]
   try:
    for tv in (-2,3):
     tau=K(tv);S=[tau,-Y,D];h,w,F,W=a.m.seven(M,H,Fc,I,r,tau,D,Y);rr=[]
     for h0,xw,yw,fg in zip(h,w,W,F):
      l=I-h0;L2=ev(M.L[2],l);rr.append([4*(fg-ev(M.L[3],h0))*yw,-((2*l-(l-4)*L2)*yw+3*L2*ev(S,h0)*xw)])
     ro=[[k*ev(E,h0)*z for z in rr[i]]for i,(k,h0)in enumerate(zip(sc,H))];sec=[]
     for z in (2,3):
      Vc=ev(fac(H[:z]+H[z+1:4]),c);sec.append([(y1+Vc*y2)/(H[z]-c)for y1,y2 in zip(ro[z],ro[4])])
     sl=[(z2-z1)/(y-x)for z1,z2 in zip(*sec)];cons=[z1-x*z2 for z1,z2 in zip(sec[0],sl)]
     got=[[z/phi for z in ro[i]]for i in(0,1)]+[cons,sl,ro[4],[sum(h0*(I-h0)*row[k]for h0,row in zip(h,rr))for k in(0,1)]]
     shots.append((tau,got))
   except (AssertionError,ValueError,ZeroDivisionError):continue
   for tau,got in shots:
    for i,row in enumerate(matrix):
     for z in (0,1):assert sum(power((s,p0),row[k])*r**r0*tau**t0 for k,(r0,t0,z0)in enumerate(bts)if z0==z)==got[i][z],(p,xx,yy,j,z,i)
   n+=1
   if n==2:break
  if n==2:starts.append(px);rects+=1
 assert rects==15 and elim(starts)==15;print(p,'all physical 48 cubic-row coefficients by 15 unisolvent unordered second pairs, each on a 2 by 2 grid of genuine fourth mates/free fifth constants using seven individual mass solves')
def literal(p,q,s,K,t):
 pr=lambda v:list(map(int,v.polynomial()));ip=K(t['prod']);split=dict(f=t['f'],s=pr(s),v=pr(ip));F,zz,x,y,n=a.m.prev.l.fields(p,split);to=lambda u:ev(u,zz);assert x!=y;want=to(t['unit']);tau=to(t['tau']);r=to(t['r'])
 for xx,yy in ((x,y),(y,x)):
  M,H,r4,Fc,D,Y,S,B=phys(p,q,F,xx,yy,tau);o,e=M.zero,M.one;c=H[-1];E=fac([M.I,r]);uc=ev(fac(H[:4]),c);fs=[[o]*j+[e]for j in range(4)]+[M.L[3]];F3=[o]*4+[Fc];m0=[[h**j for h in H]for j in range(4)]+[F3]
  aa=elim(m0,[M.mu(3,mul(E,g))for g in fs]);dd=elim(m0,[M.mu(2,mul(S,g))-M.mu(3,mul(B,g))for g in fs]);Z=[]
  for j,(h,aj,dj)in enumerate(zip(H,aa,dd)):
   l=M.I-h;ll=ev(M.L[2],l);sh,eh=ev(S,h),ev(E,h);W=ev(B,h)*aj+eh*dj;h3=ll*sh*aj-ev(M.L[3],l)*W;h4=ll*eh*sh*r4[j]-ev(M.L[4],l)*W;sc=uc*ev(fac(H[:j]+H[j+1:4]),h)if j<4 else uc;Z.append([sc*v for v in (h3,l*h3,h4,-ev(M.L[4],h)*W)])
  slope=[(z2-z1)/(yy-xx)for z1,z2 in zip(Z[2],Z[3])];cons=[z1-xx*z2 for z1,z2 in zip(Z[2],slope)];A=[Z[0],Z[1],Z[4],cons,slope];units=[det([A[i]for i in ids])for ids in combinations(range(5),4)];assert all(v!=o for v in units)and units[0]==want
 return n
def syl(A):
 o=A[0][0]*0;cols=list(product(range(2),range(3),range(4)));M=[]
 for row in A:
  for t0,z0 in product(range(2),range(3)):
   v=[o]*24
   for (r,t,z),a0 in zip(bts,row):v[cols.index((r,t0+t,z0+z))]=a0
   M.append(v)
 return M
def run():
 D=json.loads((here/'projection.json').read_text());C=json.loads((here/'joint.json').read_text())
 for tag,cases in sorted(C.items(),key=lambda z:int(z[0])):
  p=int(tag);q=cases['q'];box=D[tag];tensor(p,q,box);tally=[]
  for t in cases['parts']:
   mod=PP(t['f'],p);K=FC(modulus=PC(p)(t['f']),fq_type='FQ_NMOD');P=QC(K);s=K(list(map(int,PP([0,1],p)%mod)));ip=K(t['prod']);tau=K(t['tau']);et=K(t['eta']);r=K(t['r']);o,e=K(0),K(1)
   def at(z):return [[sum((val*s**i*z**j for i,j,val in h),o)for h in row]for row in box['mat']]
   A=at(ip);alts=at(ip+1);ranks=[elim(syl([A[j]for j in J]))for J in combinations(range(6),4)]
   assert max(ranks)<24 and any(elim(syl([alts[j]for j in J]))==24 for J in combinations(range(6),4))
   # Opposite elimination: the fifth tau, not the cubic coupling eta, is projective.
   M=[[P([row[k],row[k+2]])for k in (0,1,4,5)]for row in A];ms=[det(list(z))for z in combinations(M,4)];sg=[]
   for J in combinations(range(6),3):
    co=[(-1)**k*det([[M[i][j]for j in range(4)if j!=k]for i in J])for k in range(4)];sg.append(co[0]*co[3]-co[1]*co[2])
   T=reduce(lambda a,b:a.gcd(b),ms+sg);assert T.degree()==1 and T(tau)==o and (any(h[4]!=o for h in ms)or any(h[6]!=o for h in sg));B=[[h(tau)for h in row]for row in M];assert elim(B)==3 and elim([row[1:]for row in B],[-row[0]for row in B])==[et,r,r*et]
   d=literal(p,q,s,K,t);tally.append((len(t['f'])-1,d))
  print(p,'all 24-square four-row multiplier matrices singular at required product and at least one nonsingular at product+1; opposite fifth pencil and 5 true quartics under both literal second orders, (base, absolute) degrees',tally)
if __name__=='__main__':run()
