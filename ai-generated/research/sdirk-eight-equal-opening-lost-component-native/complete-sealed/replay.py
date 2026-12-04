"""Serially replay the 35 P34 continuation modules over a checked core overlay."""
import argparse,hashlib,os,re,signal,subprocess,time
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
for key in ('packet','ancestor','lean','library-root','output'):
    p.add_argument('--'+key, type=Path, required=True)
p.add_argument('--core-packet', type=Path, default=Path(__file__).resolve().parent.parent/'native-core',help='Independently checked P34 core packet.')
p.add_argument('--audit-receipt', type=Path, default=Path(__file__).resolve().parent/'records/lean-axioms.txt',help='Compare the accepted audit byte for byte.')
a=p.parse_args(); P=a.packet.resolve(); A=a.ancestor.resolve(); O=a.output.resolve(); lean=a.lean.resolve()
libs=sorted(a.library_root.resolve().glob('*/.lake/build/lib/lean'));assert len(libs)>=8
h=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
for row in (P/'SHA256SUMS').read_text().splitlines():
    pin,name=row.split(maxsplit=1);assert h(P/name)==pin,name
order=[]
for row in (P/'COMPILE-ORDER').read_text().splitlines():
    pin,name=row.split();assert name.endswith('.lean') and h(P.parent.parent.parent/'lean/RKCert/ReviewedNative'/name)==pin,name
    order.append(name)
assert len(order)==len(set(order))==35
r=Path('RKCert/ReviewedNative');core=a.core_packet.resolve()
lock=(P/'CORE-MANIFEST-LOCK').read_text().split()[0]; assert h(core/'SHA256SUMS')==lock,core
for row in (core/'COMPILE-ORDER').read_text().splitlines():
    pin,name=row.split();assert (A/r/name).is_file() and h(A/r/name)==pin,name
    assert (A/r/name).with_suffix('.olean').is_file(),name
O.mkdir(); ext=('.olean','.olean.private','.olean.server','.ir','.ir.sig')
for f in A.rglob('*'):
    if f.is_file() and f.name.endswith(ext):
        dest=O/f.relative_to(A);dest.parent.mkdir(parents=True,exist_ok=True);dest.symlink_to(f.resolve())
env=dict(os.environ,LEAN_PATH=':'.join(map(str,(O,*libs))))
for name in order:
    path=r/name; destination=O/path
    assert not destination.exists() and not destination.with_suffix('.olean').is_symlink(),destination
    destination.write_bytes((P.parent.parent.parent/'lean/RKCert/ReviewedNative'/name).read_bytes())
    print('Building',name,flush=True);start=time.monotonic();rss=0;stop=''
    logfile=O/(name+'.txt')
    with logfile.open('wb') as log:
        process=subprocess.Popen([str(lean),'-j1','--root=.','-o',str(path.with_suffix('.olean')),str(path)],cwd=O,env=env,stdout=log,stderr=subprocess.STDOUT,start_new_session=True)
        try:
            while True:
                pid,status,ru=os.wait4(process.pid,os.WNOHANG)
                if pid:break
                try:m=re.search(r'^VmRSS:\s+(\d+)',Path(f'/proc/{process.pid}/status').read_text(),re.M)
                except FileNotFoundError:m=None
                if m:rss=max(rss,int(m[1]))
                if rss>=3*1024**2 or time.monotonic()-start>=30:
                    stop=f'resource cap: peak RSS sampled {rss} KiB or 30 seconds';os.killpg(process.pid,signal.SIGKILL)
                    pid,status,ru=os.wait4(process.pid,0);break
                time.sleep(.04)
            process.returncode=os.waitstatus_to_exitcode(status)
        finally:
            if process.returncode is None:os.killpg(process.pid,signal.SIGKILL);process.wait()
    peak=max(rss,ru.ru_maxrss);data=logfile.read_bytes()
    print(name,f'{time.monotonic()-start:.2f}s, {peak} KiB peak RSS',flush=True)
    assert not stop and not process.returncode and peak<3*1024**2,(name,process.returncode,stop,data)
    if name.endswith('CompletionAudit.lean'):
        if a.audit_receipt is not None:assert data==a.audit_receipt.read_bytes(),name
        ax=re.findall(rb"^'([^']+)' depends on axioms: \[(.*?)\]",data,re.M|re.S)
        assert len(ax)==len({nm for nm,l in ax})==27,data
        allowed={b'propext',b'Classical.choice',b'Quot.sound'}
        assert all(set(re.findall(rb'[A-Za-z.]+',l))<=allowed for nm,l in ax),data
        assert not re.search(rb'warning:|error:|sorryAx',data),data
    else:assert not data,(name,data)
print('PASS: 34 new proof modules plus standard-only 27-declaration completion audit')
