from direct import run
from pathlib import Path
import sys
n='SDIRK9ThirdRegularFifthTranspose'
def main():
 s='module\n\npublic import Init\n\n/-! Four independent finite controls on literal eight-site interpolation. -/\n@[expose] public section\nnamespace RKCert.Portable.'+n+'\n'
 for p,q in ((151,24),(383,278)):
  for j,x in enumerate(run(p,q,False)):
   s+=f'theorem rank{p}_{j} : ({x}*{pow(x,-1,p)})%{p} = 1 := by decide\n'
 s+='end RKCert.Portable.'+n+'\nend\n';f=Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative'/(n+'.lean')
 if '--emit'in sys.argv:f.write_text(s)
 else:assert f.read_text()==s
 print('four literal eight-site determinant reciprocals at the two split controls')
if __name__=='__main__':main()
