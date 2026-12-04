from pathlib import Path
import hashlib,sys,os,importlib.util,contextlib,io
root=Path(os.environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent))
def pin(n,h):
 k=root/n;assert hashlib.sha256((k/'SHA256SUMS').read_bytes()).hexdigest()==h
 for line in (k/'SHA256SUMS').read_text().splitlines():
  sha,f=line.split();assert hashlib.sha256((k/f).read_bytes()).hexdigest()==sha
 return k
p=pin('dirk14-tilted-fourteen-marks-seven-complete-order-thirteen','720fc752b0c4dbc8f44ccd7b6cc34dc4c0d4a3eff022f749429cb8ad60de9fd1')
p5=pin('dirk14-five-terminal-rough-genuine-clean-column','d70b27ce458eb12e7d3841bc623969d26f724fbcbb1e3b71815403933e0fbaf3')
s0=importlib.util.spec_from_file_location('fiveexact',p5/'replay.py');five=importlib.util.module_from_spec(s0)
with contextlib.redirect_stdout(io.StringIO()):s0.loader.exec_module(five)
sys.path.insert(0,str(p))
from tiltsource import *
import tiltjets as ad
from math import prod,comb
ctx.dps=530;D=ad.D
def certify(f,seed):
 cv=list(map(A,seed))
 for _ in range(8):
  o,j=f(cv);d=sole(j,o);cv=[(x-y).mid()for x,y in zip(cv,d)]
 o,j=f(cv);ji=M([[z.mid()for z in row]for row in j.tolist()]).inv();rad=A('1e-255');box=[z+A(0,rad)for z in cv];disp=max(abs(z).upper()for z in ji*M([[e]for e in o]));n=len(cv);a=M([[int(i==j)for j in range(n)]for i in range(n)])-ji*f(box)[1];lip=max(sum(abs(z).upper()for z in row)for row in a.tolist());assert disp+lip*rad<rad
 return box,(disp,lip,j.det())
def rt(p,x,rad='.00001'):
 a=A(x)-A(rad);b=A(x)+A(rad);sg=p(a)>0;assert (p(a)>0 and p(b)<0)or(p(a)<0 and p(b)>0),(a,b)
 for _ in range(1050):
  z=((a+b)/2).mid();t=p(z)
  if 0 in t:break
  if(t>0)==sg:a=z
  else:b=z
 return a.union(b)
w=rt(P([A(e)for e in five.F.coeffs()]),'1.08152921981615688')
h=five.ar(five.h,w);v=five.ar(five.v,w);th=O*67/50
mm=[O];fm=[h]
for j in range(1,6):mm.append(mm[-1]*j/(th+j));fm.append(w*fm[-1]+mm[-1])
def scalar(c,der=True,save=False):
 n=ad.width=3;s,n,m=[D(x,[O if i==j else Z for i in range(3)]if der else None)for j,x in enumerate(c)]
 hh=ad.hull([D(Z),s,n,m,D(O)]);fn=lambda k:sum((z/(i+k+1)for i,z in enumerate(hh)),D(Z))
 pp=ad.lin([[fn(i+j)for i in range(4)]for j in range(4)],[-fn(j+4)for j in range(4)])+[D(O)]
 if save:return P([z.v for z in pp])
 scale=(1-m)/v;ss=[sum((q*comb(k,j)*(-scale)**j for k,q in enumerate(pp)if k>=j),D(Z))for j in range(5)]
 zr=[sum((z*fn(j+4)for j,z in enumerate(pp)),D(Z)),sum((z*r for z,r in zip(ss,mm[1:])),D(Z)),sum((z*r for z,r in zip(ss,fm)),D(Z))]
 return [z.v for z in zr],M([z.d for z in zr])if der else None
(s,n,m),rep=certify(scalar,['.6154491441423136','.23480453390932798','.048861965947120445'])
pm=scalar([s,n,m],False,True);scale=(1-m)/v;pb=pm(1-scale*X);K=P([sum((pb[k]*mm[k-j]for k in range(j+1,5)),Z)for j in range(4)]);zz=[rt(pm,z)for z in ('.93751275','.80118808','.41354419','.12211332')];old=[s*(1-u),s*u,s];f0=[s**4*oldmark[j]for j in (2,3,4)];q0,q1,eta=sole(M([[g,g*z,pm(z)]for z,g in zip(old,f0)]),[z*pm(z)for z in old]);qm=P([q0,q1]);nz(qm(eta));nz(pm(-q0/nz(q1)));fish=lambda z:pm(z)/nz(qm(z))
zzb=[(1-z)/scale for z in zz];qb=qm(1-scale*X);h3=fit0(zzb,[-e*qb(e)/nz((e-1)*K(e))for e in zzb]);h3=h3*(O/nz(h3[3]));hs=[rt(h3,z)for z in ('-.03101813','.26630338','.69349331')]+[O,w];term=[1-scale*z for z in hs];H5=hull0(term)
a=A('.411');aa=s*a;fa=(aa-eta)*fish(aa)/s**4;ea=EE(a,fa);wa=WW(a,fa,B);la=wa[0]/nz(ea[0]);gf=fish(aa)*K3(a)
def eighth(x):
 tt=s*x;fz=(tt-eta)*fish(tt)/s**4;ee=EE(x,fz);ww=WW(x,fz,B);ww=[z+(la*ri-ro)/nz(gf)*fish(tt)*K3(x)for z,ri,ro in zip(ww,ea,wa)];return M([ea,ee,ww]).det()
b=rt(eighth,'1.5932165723920346');B5=hull0(old+[aa,b*s]);clean=[Z,s,n,m,O];T=hull0(clean)*pm;TT=P([sum((T[j]/(j-i)for j in range(i+1,10)),Z)for i in range(9)]);omega=lambda z:TT(z)/nz(T.derivative()(z));kap=A('2.115885975562e-15');C3=fit0(zz,[-qm(z)**3/nz(omega(z)*pm.derivative()(z)*B5(z)*H5(z))for z in zz]);fresh=[rt(pm+kap*C3,z)for z in ('.03142155','.45361396','.78518629','.93160045')];rough=old+[aa,b*s]+fresh+term;G=hull0(rough);R=lambda z:(z,kap*qm(z)**3/nz(pm(z)*G.derivative()(z)),(z-eta)*fish(z),fish(z));U=lambda z:(z,omega(z),Z,Z)
def gen():
 hide=oldmark[1]*s**4;rows=[U(Z),(s*u,Z,hide,hide/nz(s*u-eta)),R(old[0]),R(old[1]),R(old[2]),U(s),R(aa),R(b*s)]+[R(z)for z in fresh[:3]]+[U(n),R(fresh[3]),U(m)]+[R(z)for z in reversed(term)]+[U(O)]
 c,bw,f,g=map(list,zip(*rows));return c,bw,f,g,[Z,s**3*u**3/6]+[Z]*18
if __name__=='__main__':
 print('s n m',*[x.str(10)for x in(s,n,m)]);print('contraction',*[x.str(7)for x in rep]);c,bt,f,g,h=gen();print('min output weight',min(abs(x)for x in bt if 0 not in x).str(8));print('min rough gap',min(abs(x-y)for i,x in enumerate(rough)for y in rough[:i]).str(8));print('raw suffix',*[z.str(9)for z in term])
