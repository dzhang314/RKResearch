"""Build only the anchored-output toggle of the archived native solver."""
import argparse,sys,subprocess,os,re,gzip,hashlib,json,platform
from pathlib import Path
L=Path(__file__).resolve().parent
P=argparse.ArgumentParser();P.add_argument('--source',type=Path,required=True);P.add_argument('--local-only',action='store_true');a=P.parse_args();ROOT=a.source.resolve();sys.path.insert(0,str(ROOT))
from common import *
from native import BUILD_FLAGS
def digest(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
INPUTS=('solver.cpp','common.py','native.py','design.json','models.json','methods.json','compact32-cells.json.gz','compact64-cells.json.gz','global32-cells.json.gz','global64-cells.json.gz','analytic-cells.json.gz')
H={x:digest(ROOT/x)for x in INPUTS}
dump(L/'input-hashes.json',H)
src=(ROOT/'solver.cpp').read_text()
def once(old,new):
 global src
 assert src.count(old)==1,old;src=src.replace(old,new)
once('    sums(tab.b);Step<T> step;', '''    // Output-only policy bit 2; stage code above is unchanged.
    if(policy&4){
       std::fill(w.begin(),w.end(),T(0));
       for(auto [j,a]:tab.b)if(j!=0)
          for(int l=0;l<d;l++)w[l]=ma(a,k[j][l]-k[0][l],w[l],policy&1);
       for(int l=0;l<d;l++)w[l]=k[0][l]+w[l];
    }else sums(tab.b);
    Step<T> step;''')
once('       for(int p=0;p<4;p++){','       for(int p=4;p<8;p++){') # new variants only
once('    record("compensated-stagnation",yk,c);','''    record("compensated-stagnation",yk,c);
    // Actual native corner controls for the new output expression.
    T eps=std::ldexp(one,-p-2);
    volatile T k1=one,k2=eps;
    // Correspond to the exact computed slopes in the explicit midpoint counterexample.
    volatile T dif=k2-k1;
    T mid=k1+dif;
    record("anchored-midpoint-loss",eps,mid);
    volatile T ks=x;
    T cs=fused(T(-3),ks-ks,T(0));
    cs=fused(T(1),ks-ks,cs);
    record("anchored-constant-slope",ks,ks+cs);''')
(L/'solver.cpp').write_text(src)
(L/'rhs.hpp').write_text(native_rhs_header())
c=os.environ.get('CXX','g++')
subprocess.run([c,*BUILD_FLAGS,'solver.cpp','-o','solver'],check=True,cwd=L)
asm=subprocess.check_output(['objdump','-Cd',str(L/'solver')],text=True)
blocks={}
for z in re.split(r'\n(?=[0-9a-f]+ <)',asm):
 if not re.match(r'^[0-9a-f]+ <.*(?:separate|fused)<(?:float|double)>\(',z):continue
 name=z.splitlines()[0].split('<',1)[1].split('>(',1)[0]+'>'
 ins=[s.strip()for s in z.splitlines()[1:]if re.search(r'\bv(?:fmadd|mul|add|sub)[a-z0-9]*\b',s)]
 if ins:blocks[name]=ins
for op in ('separate','fused'):
 for T,suf in [('float','ss'),('double','sd')]:
  name=next(k for k in blocks if op+'<'+T+'>'in k);s=' '.join(blocks[name])
  if op=='separate':assert re.search(r'\bvmul'+suf+r'\b',s)and re.search(r'\bvadd'+suf+r'\b',s)and 'vfmadd'not in s
  else:assert re.search(r'\bvfmadd\d+'+suf+r'\b',s)
info={'compiler':subprocess.check_output([c,'--version'],text=True).splitlines()[0],
 'flags':BUILD_FLAGS,'machine':platform.machine(),'platform':platform.platform(),'wrappers':blocks,
 'nativeSourceSHA256':digest(L/'solver.cpp'),'baseSourceSHA256':H['solver.cpp'],
 'rhsSHA256':digest(L/'rhs.hpp'),'binarySHA256':digest(L/'solver'),
 'scalarSubtractions':{s:len(re.findall(r'\bvsub'+s+r'\b',asm))for s in ('ss','sd')},'runs':{},'probes':{}}
assert all(info['scalarSubtractions'].values())
def hx(v,fmt):return f'{bits_exact(Q(v),fmt):x}'
def tables(fmt):
 p=L/f'tables{fmt}.txt'
 with p.open('w')as f:
  f.write(str(len(METHODS))+'\n')
  def row(r):f.write(str(len(r))+' '+' '.join(f'{i} {hx(v,fmt)}'for i,v in r)+'\n')
  for z in METHODS.values():
   A,b,c=table(z,fmt);f.write(f"{z['index']} {len(A)}\n")
   for r in A:row(r)
   row(b);f.write(' '.join(hx(x,fmt)for x in c)+'\n')
 return p
def testcases(fmt,glob):
 p=L/f'{"global"if glob else "local"}{fmt}.txt'
 with p.open('w')as f:
  for idx,(m,v,a,st,N,h)in enumerate(cases(fmt,glob)):
   t,y=inputs(st,fmt);f.write(f"{idx} {v['index']} {m['index']} {N} "+' '.join(hx(x,fmt)for x in (t,h,*y))+'\n')
 return p,idx+1
for fmt in FORMATS:
 p=subprocess.run([str(L/'solver'),'probe',str(fmt),'0'],stdout=subprocess.PIPE,stderr=subprocess.PIPE,check=True)
 z={s.split()[0]:[int(x,16)for x in s.split()[1:]]for s in p.stdout.decode().splitlines()}
 q=FORMATS[fmt][0];assert z['anchored-midpoint-loss']==[bits_exact(pow2(-q-2),fmt),0]
 assert z['anchored-constant-slope']==[bits_exact(1+2*pow2(-q),fmt)]*2
 info['probes'][str(fmt)]={'midpoint':z['anchored-midpoint-loss'],'constant':z['anchored-constant-slope'],'environment':p.stderr.decode().strip()}
 t=tables(fmt)
 for glob in (False,True):
  if glob and a.local_only:continue
  p,N=testcases(fmt,glob);name=('global'if glob else 'local')+str(fmt)
  raw=L/(name+'.native');out=L/(name+'.native.gz')
  with raw.open('wb')as f:
   r=subprocess.run([str(L/'solver'),'run',str(fmt),'0',str(t),str(p)],stdout=f,stderr=subprocess.PIPE,check=True)
  report=r.stderr.decode().strip()
  assert f'records={4*N} nonfinite=0 flags=0'in report,report
  with raw.open('rb')as f,gzip.GzipFile(out,'wb',mtime=0)as g:
   for x in iter(lambda:f.read(1<<20),b''):g.write(x)
  info['runs'][name]={'records':4*N,'report':report,'tableInputsSHA256':digest(t),'caseInputsSHA256':digest(p),
    'rawTextSHA256':digest(raw),'compressedSHA256':digest(out)}
  raw.unlink()
  print(name,4*N,info['runs'][name]['rawTextSHA256'],flush=True)
dump(L/'hardware.json',info)
print('native anchored toggle only, all probes passed',flush=True)
