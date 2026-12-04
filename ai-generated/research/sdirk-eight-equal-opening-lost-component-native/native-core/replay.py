"""Rebuild the new P34 finite-core sources over separately verified P31 objects."""
import argparse,hashlib,os,re,signal,subprocess,time
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
for x in ('ancestor','lean','library-root','output'): p.add_argument('--'+x, type=Path,required=True)
a=p.parse_args(); here=Path(__file__).resolve().parent
out=a.output.resolve();base=a.ancestor.resolve();ln=a.lean.resolve()
libs=sorted(a.library_root.resolve().glob('*/.lake/build/lib/lean')); assert len(libs)>=8
h=lambda f: hashlib.sha256(f.read_bytes()).hexdigest()
for row in (here/'SHA256SUMS').read_text().splitlines():
  pin,f=row.split(maxsplit=1); assert h(here/f)==pin,(pin,f)
for row in (here/'ANCESTOR-SOURCES').read_text().splitlines():
  if not row or row.startswith('#'):continue
  pin,f=row.split(); path=Path(f); src=base/path
  if src.exists(): assert h(src)==pin,(src,pin)
  assert (base/path.with_suffix('.olean')).is_file(),path
out.mkdir()
keep=('.olean','.olean.private','.olean.server','.ir','.ir.sig')
for f in base.rglob('*'):
  if f.is_file() and f.name.endswith(keep):
    new=out/f.relative_to(base);new.parent.mkdir(parents=True,exist_ok=True);new.symlink_to(f.resolve())
r=Path('RKCert/ReviewedNative');(out/r).mkdir(parents=True,exist_ok=True)
env=dict(os.environ,LEAN_PATH=':'.join(map(str,(out,*libs))))
order=[x.split()[1] for x in (here/'COMPILE-ORDER').read_text().splitlines()]
audit='SDIRK8Split337CoreAudit.lean';assert audit not in order
for n in (*order,audit):
  f=r/n; (out/f).write_bytes((here.parent.parent.parent/'lean/RKCert/ReviewedNative'/n).read_bytes()); start=time.monotonic();rss=0
  log=out/(n+'.txt')
  with log.open('wb') as stream:
    proc=subprocess.Popen([str(ln),'-j1','--root=.','-o',str(f.with_suffix('.olean')),str(f)],cwd=out,env=env,stdout=stream,stderr=subprocess.STDOUT,start_new_session=True)
    stop=''
    try:
      while True:
        pid,status,ru=os.wait4(proc.pid,os.WNOHANG)
        if pid: break
        try: m=re.search(r'^VmRSS:\s+(\d+)',Path(f'/proc/{proc.pid}/status').read_text(),re.M)
        except FileNotFoundError: m=None
        if m:rss=max(rss,int(m[1]))
        if rss>=3*1024**2 or time.monotonic()-start>=30:
          stop=f'caps exceeded: {rss} KiB peak or 30 seconds';os.killpg(proc.pid,signal.SIGKILL)
          pid,status,ru=os.wait4(proc.pid,0);break
        time.sleep(.04)
      proc.returncode=os.waitstatus_to_exitcode(status)
    finally:
      if proc.returncode is None: os.killpg(proc.pid,signal.SIGKILL);proc.wait()
  peak=max(ru.ru_maxrss,rss);print(f'{n}: {time.monotonic()-start:.2f}s, {peak} KiB peak RSS',flush=True)
  data=log.read_bytes(); want=(here/'records/axioms.txt').read_bytes() if n==audit else b''
  assert not stop and not proc.returncode and peak<3*1024**2 and data==want,(n,stop,proc.returncode,data)
print('PASS: 12 fresh proof modules plus identical 16-declaration axiom audit')
