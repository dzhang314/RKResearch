"""Fresh original bounded norm and two wholly independent full finite characteristic controls."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from functools import lru_cache
import json,sys
D=Path(__file__).resolve().parent;C=D.parent
def dep(name,folder,file):
 sys.path.insert(0,str(C/folder));return SourceFileLoader(name,str(C/folder/file)).load_module()
old=dep('sevenFieldBoundedCRT','sdirk-eight-depth-eight-clean-double-one-six-field-cover','projection.py')
S=dep('dirtyPhysicalCovariances','sdirk-eight-depth-eight-clean-double-one-third-not-donor','symbolic.py')
sq5=dep('dirtyOriginalFiveSquare','sdirk-eight-depth-eight-dirty-long-five-site-square','certify.py')
sq7=dep('dirtyOriginalSevenSquare','sdirk-eight-depth-eight-dirty-late-square-minors','certify.py')
from flint import fmpz_mpoly_ctx as ZM,fmpz_poly as Z,nmod_mpoly_ctx as MM,nmod_poly as F
from hashlib import sha256
from math import prod
from ctypes import CDLL
@lru_cache(None)
def inputs():
 _,_,_,rr=S.prep();a,b=[S.down(t)for t in rr[:2]];K=a.context();g,v,x=K.gens();raw=old.facts();L=K.from_dict({(i,j,0):int(y)for i,j,y in raw['L']});D42={(i,j):int(y)for i,j,y in raw['D42']};sub=g**5*v**3*(v-1)**2*(v-2)
 E=[]
 for z,k in [(a,L*sub),(b,sub)]:
  u,r=divmod(z,k);assert r.is_zero();c=u.content()if u.leading_coefficient()>0 else -u.content();E.append(u//c)
 fs,_,_=sq5.rows();pts,meta=sq7.build();j,ix,ns,rawf,s,q=pts[-1];assert j==7 and ix==(1,2,3)and len(q)==1;ft=q[0]
 assert [z.degrees()for z in [*E,fs,ft]]==[(9,3,3),(27,12,3),(80,49,8),(63,31,8)]
 return [*E,fs,ft],D42
def fields():
 raw=old.facts();K=ZM.get(('g','v'));key=lambda n:K.from_dict({(i,j):int(t)for i,j,t in raw[n]});rr=key('D42').resultant(key('D9'),1);d=rr.to_dict();r=Z([int(d.get((i,0),0))for i in range(rr.degrees()[0]+1)]);f4=Z([1,-20,180,-840,1680]);assert [(z,n)for z,n in r.factor()[1]if z.degree()==4]==[(f4,6)]
 orig=json.loads((C/'sdirk-eight-depth-eight-clean-double-one-six-field-cover/fields.json').read_text());return {**{k:Z(list(map(int,s)))for k,s in orig.items()},'4':f4}
def run(w):
 (e,c,f,t),D42=inputs();inner=old.sparse(e.resultant(t,2));p,c0=old.reparam(D42);q,c1=old.reparam(inner);da,va,_=old.coeff(p);db,vb,_=old.coeff(q);bp,bq=[sum(abs(t)for t in z.values()).bit_length()for z in(p,q)];bound=bp*vb+bq*va;N=1<<(da*vb+db*va).bit_length()
 assert (da,va,db,vb,len(inner),bp,bq,bound,N)==(42,18,253,117,27177,100,604,22572,16384)
 print('complete original inner bidegree (253,117), 27177 terms; two primitive reparameterization contents',c0,c1,'; L1 coefficient bits',bp,bq,flush=True)
 lib=CDLL(str(old.compile_(w,'fnorm')));grid=CDLL(str(old.compile_(w,'grid')));lp=old.compile_(w,'lift',['-lgmp']);prs,M=old.primes(bound,N);assert len(prs)==730 and M.bit_length()==22596 and M>2**(bound+1)
 dump=w/'residues';dump.mkdir()
 for pr,gen in prs:(dump/(str(pr)+'.u32')).write_bytes(bytes(old.norm(lib,p,q,pr,gen)))
 fp=dump/'mods.txt';fp.write_text(' '.join(map(str,[len(prs),N,*[pr for pr,_ in prs]]))+'\n');target=dump/'norm.hex';old.subprocess.run([str(lp),str(fp),str(dump),str(target)],check=True)
 cf=[int(s,16)for s in open(target)];h=Z(cf);h0=h.content();k=next(i for i,t in enumerate(cf)if t);dk=sha256(target.read_bytes()).hexdigest()
 assert(len(cf),h.degree(),k,max(abs(y).bit_length()for y in cf),h0.bit_length(),dk)==(16384,8544,696,18523,1249,'3c47a7919cd7e2363d632fdd59bb019f625d780f1ed5d7f77ac2ed462154ccf8')
 print('730 primes, 22596 product bits vs coefficient bound <2^22572. Reconstructed degree 8544, origin order 696, largest coefficient 18523 bits, integer content 1249 bits',flush=True);print('padded centered-hex SHA256',dk,flush=True)
 bs=fields();ex={'72':6,'42':12,'84':2,'4':12,'3:1':2,'3:2':4,'3:3':6};fct=prod((old.bg(z)**ex[n]for n,z in bs.items()),start=Z([1]));hh=Z(list(h//h0)[k:]);co,r=divmod(hh,fct);assert r.is_zero()and co.degree()==6660
 print('exact original boundary divisions: origin^696; degree72^6, 42^12, 84^2, three cubics^2,^4,^6, quartic^12; divided degree 6660',flush=True)
 jobs=[]
 for pr in (65537,786433):
  assert all(z!=pr for z,_ in prs);gen=next(i for i in range(2,pr)if pow(i,(pr-1)//2,pr)==pr-1);red=F([int(y%pr)for y in cf],pr);assert red==F(list(old.norm(lib,p,q,pr,gen)),pr);steps=[old.direct_grid(grid,p,q,pr,red)];d=F([int(y%pr)for y in co],pr);assert d.degree()==6660
  assert all(d.gcd(F(list(map(int,old.bg(z))),pr)).is_one()for z in bs.values());M=MM.get(('g','v','x'),pr);mf=lambda z:M.from_dict({ij:int(c)%pr for ij,c in z.to_dict().items()});gds=[]
  for i,(a,b)in enumerate(((c,t),(e,f))):
   a,b=mf(a),mf(b);assert a.degrees()[2]==3 and b.degrees()[2]==8;rr=old.sparse(a.resultant(b,2));assert max(j for h,j in rr)==a.degrees()[2]*b.degrees()[1]+a.degrees()[1]*b.degrees()[2]
   tmp=F(list(old.norm(lib,D42,rr,pr,gen)),pr);steps.append(old.direct_grid(grid,D42,rr,pr,tmp));z=F([int(y)*pow(2,-h,pr)%pr for h,y in enumerate(tmp)],pr)
   if i==1:jobs.append([pr,list(map(int,d)),list(map(int,z%d))])
   d=d.gcd(z);gds.append(d.degree())
  assert gds==[1620,0];print('fresh full NTT and independent equispaced padded scalar resultant grids',pr,steps,'gcd orders',gds,flush=True)
 return jobs
if __name__=='__main__':
 w=Path(sys.argv[1]).resolve();w.mkdir(parents=True,exist_ok=True);assert not list(w.iterdir());z=json.dumps(run(w),separators=(',',':'))+'\n'
 if '--emit'in sys.argv:(D/'final-units.json').write_text(z)
 else:assert (D/'final-units.json').read_text()==z
