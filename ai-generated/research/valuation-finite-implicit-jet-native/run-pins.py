"""Compile exactly the leased sources, serially and with hard resource stops."""
import argparse
from hashlib import sha256
import os,re,signal,subprocess,time
from pathlib import Path

p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--output',required=True,type=Path)
p.add_argument('sources',nargs='+')
a=p.parse_args(); root=a.output.resolve(); assert root.is_dir()
env=dict(os.environ,LEAN_PATH=str(root)+':'+os.environ['LIBS'])
R=Path('RKCert/ReviewedNative')
for spec in a.sources:
    raw,pin=spec.rsplit(':',1); src=Path(raw); data=src.read_bytes(); assert sha256(data).hexdigest()==pin
    stem=src.stem; dest=R/src.name
    assert not (root/dest).is_symlink() and not (root/dest.with_suffix('.olean')).exists()
    (root/dest).write_bytes(data)
    print('BEGIN',stem,pin[:8],flush=True)
    log=root/(stem+'-'+pin[:8]+'.log');t=time.monotonic();rss=0;stop=None
    with log.open('wb') as w:
        proc=subprocess.Popen([os.environ['LEAN_BIN'],'-j1','--root=.','-o',str(dest.with_suffix('.olean')),str(dest)],
            cwd=root,env=env,stdout=w,stderr=subprocess.STDOUT,start_new_session=True)
        try:
            while True:
                pid,status,usage=os.wait4(proc.pid,os.WNOHANG)
                if pid:break
                try:m=re.search(r'^VmRSS:\s+(\d+)',Path(f'/proc/{proc.pid}/status').read_text(),re.M)
                except FileNotFoundError:m=None
                if m:rss=max(rss,int(m[1]))
                if rss>=3000000 or time.monotonic()-t>=30:
                    stop='resource cap'
                    os.killpg(proc.pid,signal.SIGKILL);pid,status,usage=os.wait4(proc.pid,0);break
                time.sleep(.025)
            proc.returncode=os.waitstatus_to_exitcode(status)
        finally:
            if proc.returncode is None:os.killpg(proc.pid,signal.SIGKILL);proc.wait()
    peak=max(rss,usage.ru_maxrss);line=log.read_text()
    print('elapsed',round(time.monotonic()-t,3),'peak_rss_KiB',peak,'exit',proc.returncode,'stop',stop,flush=True)
    print(line,end='',flush=True)
    assert not (proc.returncode or stop or peak>=3*1024**2),stem
    if stem.endswith('Audit'):
        pairs=re.findall(r"^'([^']+)' depends on axioms: \[(.*?)\]",line,re.M|re.S)
        assert pairs and len(pairs)==len({n for n,v in pairs})
        assert all(set(z.strip() for z in v.split(','))<={'propext','Classical.choice','Quot.sound'}
                   for n,v in pairs) and 'warning:' not in line and 'error:' not in line
    else:
        assert not line, 'unexpected diagnostic'
print('PASS-SERIAL',flush=True)
