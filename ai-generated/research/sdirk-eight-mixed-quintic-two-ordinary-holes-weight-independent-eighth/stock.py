"""Check the public module plus a separate downstream consumer from an empty working directory."""
from pathlib import Path
import os,sys,subprocess,shutil
def go(lean,ww):
 wd=Path(ww).resolve();p=Path('RKCert/ReviewedNative/SDIRK8MixedQuinticTwoOrdinaryHolesWeightIndependentEighth.lean');(wd/p.parent).mkdir(parents=True,exist_ok=True)
 shutil.copy(Path(__file__).resolve().parents[2]/'lean'/p,wd/p);env={**os.environ,'LEAN_PATH':str(wd)}
 run=lambda ls:subprocess.run([lean,*ls],cwd=wd,env=env,check=True)
 run(['--version']);run(['--root=.','-o',str(p.with_suffix('.olean')),str(p)])
 c=wd/'Consumer.lean';keys=[z.split()[1] for z in (wd/p).read_text().splitlines() if z.startswith('theorem ')];assert len(keys)==12
 c.write_text('module\npublic import RKCert.ReviewedNative.SDIRK8MixedQuinticTwoOrdinaryHolesWeightIndependentEighth\n'+''.join('#check RKCert.Portable.SDIRK8MixedQuinticTwoOrdinaryHolesWeightIndependentEighth.'+z+'\n' for z in keys));run(['--root=.',c.name])
if __name__=='__main__':go(sys.argv[1],sys.argv[2])
