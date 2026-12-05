#!/usr/bin/env python3
"""Build strict native binary and run frozen tests. All inputs are exact IEEE bits."""
from common import *
import argparse,subprocess,gzip,hashlib,re,platform,os,sys
BUILD_FLAGS=['-std=c++20','-O3','-fno-fast-math','-ffp-contract=off','-frounding-math','-fno-tree-vectorize','-mavx','-mfma']
def hashfile(p):
    hh=hashlib.sha256()
    with open(p,'rb')as f:
        for z in iter(lambda:f.read(1<<20),b''):hh.update(z)
    return hh.hexdigest()
def build():
    (BASE/'rhs.hpp').write_text(native_rhs_header())
    c=os.environ.get('CXX','g++')
    cmd=[c,*BUILD_FLAGS,'solver.cpp','-o','solver']
    subprocess.run(cmd,check=True,cwd=BASE)
    asm=subprocess.check_output(['objdump','-Cd',str(BASE/'solver')],text=True)
    # Extract wrappers specifically, rather than counting unrelated standard-library instructions.
    blocks={}
    for z in re.split(r'\n(?=[0-9a-f]+ <)',asm):
        if not re.match(r'^[0-9a-f]+ <.*(?:separate|fused)<(?:float|double)>\(',z):continue
        name=z.splitlines()[0].split('<',1)[1].split('>(',1)[0]+ '>'
        # Any cloned wrapper has the same arithmetic contract.
        instructions=[l.strip()for l in z.splitlines()[1:]if re.search(r'\bv(?:fmadd|mul|add|sub)[a-z0-9]*\b',l)]
        if instructions: blocks[name]={'header':z.splitlines()[0],'instructions':instructions}
    for op in ('separate','fused'):
        for T,suf in [('float','ss'),('double','sd')]:
            k=next(k for k in blocks if op+'<'+T+'>'in k);a=' '.join(blocks[k]['instructions'])
            if op=='separate':assert re.search(r'\bvmul'+suf+r'\b',a)and re.search(r'\bvadd'+suf+r'\b',a)and 'vfmadd' not in a,(k,a)
            else:assert re.search(r'\bvfmadd\d+'+suf+r'\b',a),(k,a)
    cpu=Path('/proc/cpuinfo').read_text().split('\n\n')[0]
    info=dict(compiler=subprocess.check_output([c,'--version'],text=True).splitlines()[0],flags=BUILD_FLAGS,
        platform=platform.platform(),machine=platform.machine(),cpu=cpu,binarySHA256=hashfile(BASE/'solver'),
        sourceSHA256=hashfile(BASE/'solver.cpp'),rhsSHA256=hashfile(BASE/'rhs.hpp'),wrappers=blocks,
        allFMAInstructionCount=len(re.findall(r'\bvfmadd(?:132|213|231)(?:ss|sd|ps|pd)\b',asm)),
        ldVersion=subprocess.check_output(['ldd','--version'],text=True).splitlines()[0])
    return info
def hx(v,fmt):return f'{bits_exact(Q(v),fmt):x}'
def write_tables(fmt):
    path=BASE/f'tables{fmt}.txt'
    with open(path,'w')as f:
        f.write(str(len(METHODS))+'\n')
        def row(v):
            f.write(str(len(v))+' '+ ' '.join(f'{i} {hx(a,fmt)}'for i,a in v)+'\n')
        for z in METHODS.values():
            A,b,c=table(z,fmt);f.write(f"{z['index']} {len(A)}\n")
            for r in A:row(r)
            row(b);f.write(' '.join(hx(x,fmt)for x in c)+'\n')
    return path
def write_cases(fmt,glob):
    path=BASE/f'{"global"if glob else "local"}{fmt}.txt'
    with open(path,'w')as f:
        for idx,(m,v,a,st,N,h) in enumerate(cases(fmt,glob)):
            t,y=inputs(st,fmt);s=' '.join(hx(x,fmt)for x in (t,h,*y))
            f.write(f"{idx} {v['index']} {m['index']} {N} {s}\n")
    return path,idx+1
def run_native(run,fmt,ftz,extra,output=None):
    cmd=[str(BASE/'solver'),run,str(fmt),str(ftz),*map(str,extra)]
    if output:
        with open(output,'wb')as f:
            p=subprocess.run(cmd,stdout=f,stderr=subprocess.PIPE,check=True)
        return p.stderr.decode()
    p=subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.PIPE,check=True)
    return p.stdout.decode(),p.stderr.decode()
def main():
    a=argparse.ArgumentParser();a.add_argument('--probe-only',action='store_true');a=a.parse_args()
    info=build();info['runs']={};probes={}
    for fmt in FORMATS:
        for ftz in (0,1):
            z,err=run_native('probe',fmt,ftz,[])
            probes[f'{fmt}/{ftz}']={u.split()[0]:[int(x,16)for x in u.split()[1:]]for u in z.splitlines()}
            info['runs'][f'probe/{fmt}/{ftz}']=err.strip()
        if a.probe_only:continue
        T=write_tables(fmt)
        for glob in (False,True):
            case,N=write_cases(fmt,glob);name=('global'if glob else 'local')+str(fmt);out=BASE/(name+'.native')
            err=run_native('run',fmt,0,[T,case],out)
            assert f'records={4*N} nonfinite=0 flags=0' in err,err
            digest=hashfile(out);gc=BASE/(name+'.native.gz')
            with open(out,'rb')as f,gzip.GzipFile(gc,'wb',mtime=0)as g:
                for z in iter(lambda:f.read(1<<20),b''):g.write(z)
            info['runs'][name]={'report':err.strip(),'records':4*N,'caseInputsSHA256':hashfile(case),
              'tableInputsSHA256':hashfile(T),'rawTextSHA256':digest,'compressedSHA256':hashfile(gc)}
            out.unlink()
            print(name,4*N,digest,flush=True)
    dump(BASE/'hardware.json',info);dump(BASE/'probes.json',probes)
    print(json.dumps(probes,indent=1),flush=True)
if __name__=='__main__':main()
