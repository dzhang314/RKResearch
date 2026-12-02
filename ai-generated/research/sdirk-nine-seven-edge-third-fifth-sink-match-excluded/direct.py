"""Recalibrate on physical distinct heads; solve a different cubic coefficient pencil and split the true second pair."""
from pathlib import Path
from itertools import combinations
from functools import reduce
import json,importlib.util
from flint import nmod_poly as PP,fq_default_ctx as FC,fq_default_poly_ctx as QC,fmpz_mod_poly_ctx as PC
here=Path(__file__).resolve().parent;pre=here.parent/'sdirk-nine-seven-edge-third-second-sink-match-excluded'
sp=importlib.util.spec_from_file_location('literal_previous',pre/'direct.py');m=importlib.util.module_from_spec(sp);sp.loader.exec_module(m);L=m.L;ev=L.ev;fac=L.fac;mul=L.mul;elim=L.elim;det=L.det
def physical(p,q,K,x,y):
 M=L.Model(K,p,q);e,o=M.one,M.zero;c=3*M.q;H=[M.u,M.v,x,y,c];M.old=lambda _:H;r4=M.card(4,H);U=fac(H[:4]);uc=ev(U,c);Fc=M.mm[7][0]/r4[4];w=uc/Fc;l=M.L[3];G=mul([-c,e],l)
 a,b=elim([[M.mu(3,[o]*j+g)for g in (G,M.L[4])]for j in range(2)],[w*M.mu(3,[o]*j+l)-M.mu(3,[o]*j+U)for j in range(2)])
 V=[u+v+b*t for u,v,t in zip(U,mul([-w-a*c,a],l),M.L[4])];D,Y=[M.mu(2,[o]*k+V)for k in (1,2)];tau=M.I*(Y-M.I*D);S=[tau,-Y,D];B=elim([[M.mu(3,g),M.mu(3,[o]+g)]for g in (M.L[4],G)],[M.mu(2,mul(S,g))for g in (M.L[4],G)]);return M,H,r4,Fc,D,Y,S,B
def tensor(p,q,box):
 K=FC(p,1,fq_type='FQ_NMOD');pairs=0;starts=[];matrix=box['mat'];power=lambda t,h:sum((v*t[0]**i*t[1]**j for i,j,v in h),K(0))
 ids=[(x,y)for y in range(20,35)for x in range(2,18)]
 # Unisolvent grid on the actual original row monomials (total degree at most four).
 terms=[(i,n-i)for n in range(5)for i in range(n+1)]
 for xx,yy in ids:
  if pairs==15:break
  x,y=K(xx),K(yy);s=x+y;v=x*y;px=[s**i*v**j for i,j in terms]
  if elim(starts+[px])<=len(starts):continue
  try:M,H,r4,Fc,D,Y,S,B=physical(p,q,K,x,y)
  except (AssertionError,ValueError,ZeroDivisionError):continue
  c=H[-1];e,o=M.one,M.zero;uc=ev(fac(H[:4]),c);phi=(x-c)*(y-c);sc=[uc*ev(fac(H[:i]+H[i+1:4]),h)if i<4 else uc for i,h in enumerate(H)];basis=[]
  for j,n in combinations(range(3,13),2):
   r,t=K(j),K(n);eb=[e,r*t,-r-t];E=[eb[1],eb[2],e]
   if r in H or t in H or elim(basis+[eb])<=len(basis):continue
   try:h,w,F,W=m.seven(M,H,Fc,r,t,S[0],D,Y)
   except (AssertionError,ValueError,ZeroDivisionError):continue
   rr=[]
   for h0,a,b,g in zip(h,w,W,F):
    l=M.I-h0;L2=ev(M.L[2],l);rr.append([4*(g-ev(M.L[3],h0))*b,-((2*l-(l-4)*L2)*b+3*L2*ev(S,h0)*a)])
   ro=[[k*ev(E,h0)*f for f in rr[i]]for i,(k,h0)in enumerate(zip(sc,H))];sec=[]
   for j in (2,3):
    vc=ev(fac(H[:j]+H[j+1:4]),c);sec.append([(a+vc*b)/(H[j]-c)for a,b in zip(ro[j],ro[4])])
   sl=[(b-a)/(y-x)for a,b in zip(*sec)];cons=[a-x*b for a,b in zip(sec[0],sl)]
   got=[[v/phi for v in ro[i]]for i in(0,1)]+[cons,sl,ro[4],[sum(h0*(M.I-h0)*row[k]for h0,row in zip(h,rr))for k in(0,1)]]
   for i,row in enumerate(matrix):
    for k in (0,1):assert sum(power((s,v),row[3*k+j])*eb[j]for j in range(3))==got[i][k],(p,xx,yy,i,k)
   basis.append(eb)
   if len(basis)==3:break
  if len(basis)!=3:continue
  starts.append(px);pairs+=1
 assert pairs==15 and elim(starts)==15;print(p,'literal Hermite and both second orders, all degree-four row coefficients from 15 unisolvent unordered pairs, three independent fourth quadratics and seven physical-coordinate mass solves per section')
def literal(p,q,s,K,t):
 pr=lambda a:list(map(int,a.polynomial()));g=K(t['prod']);split=dict(f=t['f'],s=pr(s),v=pr(g));F,zz,x,y,n=m.prev.l.fields(p,split);to=lambda a:ev(a,zz);assert x!=y;want=to(t['unit']);E=list(map(to,t['E']))
 for xx,yy in ((x,y),(y,x)):
  M,H,r4,Fc,D,Y,S,B=physical(p,q,F,xx,yy);o,e=M.zero,M.one;c=H[-1];assert S[0]==to(t['tau']);uc=ev(fac(H[:4]),c);fs=[[o]*j+[e]for j in range(4)]+[M.L[3]];F3=[o]*4+[Fc];m0=[[h**j for h in H]for j in range(4)]+[F3]
  aa=elim(m0,[M.mu(3,mul(E,g))for g in fs]);dd=elim(m0,[M.mu(2,mul(S,g))-M.mu(3,mul(B,g))for g in fs]);Z=[]
  for j,(h,a,d)in enumerate(zip(H,aa,dd)):
   l=M.I-h;ll=ev(M.L[2],l);sh,eh=ev(S,h),ev(E,h);W=ev(B,h)*a+eh*d;h3=ll*sh*a-ev(M.L[3],l)*W;h4=ll*eh*sh*r4[j]-ev(M.L[4],l)*W;sc=uc*ev(fac(H[:j]+H[j+1:4]),h)if j<4 else uc;Z.append([sc*v for v in (h3,l*h3,h4,-ev(M.L[4],h)*W)])
  slope=[(v-u)/(yy-xx)for u,v in zip(Z[2],Z[3])];cons=[a-xx*b for a,b in zip(Z[2],slope)];A=[Z[0],Z[1],Z[4],cons,slope];units=[det([A[i]for i in ids])for ids in combinations(range(5),4)];assert all(v!=o for v in units)and units[0]==want
 return n
def run():
 pp=json.loads((here/'projection.json').read_text());jj=json.loads((here/'joint.json').read_text())
 for ps,vv in sorted(jj.items(),key=lambda t:int(t[0])):
  p=int(ps);q=vv['q'];tensor(p,q,pp[ps]);rows=pp[ps]['mat'];summary=[]
  for v in vv['parts']:
   f=PP(v['f'],p);K=FC(modulus=PC(p)(v['f']),fq_type='FQ_NMOD');pol=QC(K);s=K(list(map(int,PP([0,1],p)%f)));P=pol.gen();ip=K(v['prod']);et=K(v['eta']);ee=list(map(K,v['E']));zero=K(0)
   # Different 20-by-four cubic-coefficient determinantal projection, mixing all triple witnesses
   # before seeking the single common product, instead of only four-triple banks on four source rows.
   rr=[[sum((int(a)*s**i*P**j for i,j,a in col),pol.zero())for col in r]for r in rows];at=[[[z[j],z[j+3]]for j in range(3)]for z in rr];cc=[]
   for ids in combinations(range(6),3):
    A=[at[j]for j in ids];cs=[pol.zero()for _ in range(4)]
    from itertools import permutations,product
    for pm in permutations(range(3)):
     sg=(-1)**sum(x>y for i,x in enumerate(pm)for y in pm[i+1:])
     for dt in product((0,1),repeat=3):
      u=sg
      for i in range(3):u=u*A[i][pm[i]][dt[i]]
      cs[sum(dt)]+=u
    cc.append(cs)
   G=pol.zero()
   for ids in combinations(range(20),4):
    h=det([cc[j]for j in ids]);G=G.gcd(h)
    if G.degree()==1:break
   assert G.degree()==1 and G(ip)==zero;Sx=[[pol([col[0](ip),col[1](ip)])for col in r]for r in at];eg=reduce(lambda a,b:a.gcd(b),(m.prev.det3(*A)for A in combinations(Sx,3)))
   assert eg.degree()==1 and eg(et)==zero and m.prev.three([[d[1]for d in r]for r in Sx],3)
   ray=m.prev.three([[d(et)for d in r]for r in Sx],2);assert ray[0]!=zero and ray[1]==ee[0]*ray[0]and ray[2]==ee[1]*ray[0];d=literal(p,q,s,K,v);summary.append((f.degree(),d))
  print(p,'independent mixed 20-row minors, signed pencil and both literal second assignments in actual splitting fields (base, absolute)',summary)
if __name__=='__main__':run()
