"""Split the native 32-row final polynomial grid without relaxing its degree bound."""
from pathlib import Path
import sys
d=Path(sys.argv[1])
for nn in ('One','Two'):
 root='SDIRK8Projective'+nn+'SilentNodal'
 f=d/(root+'Grid.lean');a=f.read_text()
 hdr,body=a.split('set_option maxRecDepth',1);prf,tail=body.split('theorem resultForm_read',1)
 end=tail[tail.index('\nend '):]
 for j in range(8):
  sh='set_option maxRecDepth 32768 in\nset_option maxHeartbeats 14000000 in\n'
  text=hdr.replace('public import RKCert.ReviewedNative.'+root+'CoeffZero\npublic import RKCert.ReviewedNative.'+root+'CoeffOne\npublic import RKCert.ReviewedNative.'+root+'CoeffTwo','public import RKCert.ReviewedNative.'+root+'Forms')
  theorem=f"theorem rows{j} : (List.range' {4*j} 4).all (rowCheck resultFormCircuit)=true:=by decide"
  (d/f'{root}Rows{j}.lean').write_text(text+sh+theorem+'\n'+end)
 idx=hdr.index('\n@[expose]');hdr=hdr[:idx]+''.join('public import RKCert.ReviewedNative.'+root+'Rows'+str(j)+'\n'for j in range(8))+hdr[idx:]
 lst=' ++ '.join(f"List.range' {4*j} 4" for j in range(8))
 proof=f'theorem resultForm_receipt : GridCircuit.check resultFormCircuit=true:=by\n  change ({lst}).all (rowCheck resultFormCircuit)=true\n  simp only [List.all_append,'+','.join('rows'+str(j)for j in range(8))+',Bool.true_and]\n\n'
 f.write_text(hdr+proof+'theorem resultForm_read'+tail)
