from pathlib import Path
from hashlib import sha256
import sys,os,json
from flint import fmpz_poly as Z, nmod_poly as fp
from pairs import phase,R
out=Path(sys.argv[1]);mods=json.loads((R/'sdirk-eight-depth-nine-no-vertical-ends/controls.json').read_text())
def z(t):return Z([int(x)for x in t])
def listz(t):return '['+','.join(str(int(x))for x in t)+']'
def l1(t):return sum(abs(int(x))for x in t)
def generate(u):
 p=1009;N=['One','Two'][u-1];d=Z(next(a['field']for a in mods if a['kind']=='single'and a['u']==u))
 def got(rs,b,dp):
  W=Z([1]);Wp=fp([1],p);boundW=1
  for r in rs:W*=z(r);Wp*=r;boundW*=l1(z(r))
  aa,rem=divmod(fp([1],p)-b*Wp,dp);assert not rem
  a=z(aa);b=z(b);j=(a*d+b*W-1)//p
  assert a*d+b*W==1+p*j
  base=2**(l1(a)*l1(d)+l1(b)*boundW+1+p*l1(j)+1).bit_length()
  ns='RKResearch.Certified.Graded.VerticalSexticProjection.'+N
  buf='module\n\npublic import RKCert.ReviewedNative.ScalarFibrePackedProduct\npublic import RKCert.ReviewedNative.SDIRK8SingularProjection'+N+'Data\n\n@[expose] public section\nnamespace '+ns+'\nopen IntegerPolyRootReplay IntegerPolyRootReplay.Packing.ProductUnit Polynomial\n\n'
  buf+='def projectiveNumerators : List ZP := ['+','.join(listz(r)for r in rs)+']\n'
  for key,values in [('projectiveBezout',a),('projectiveInverse',b),('projectiveCorrection',j)]:
   if len(values)<=128:buf+='def '+key+' : ZP := '+listz(values)+'\n'
   else:
    parts=[]
    for j0 in range(0,len(values),64):
     part=key+'Part'+str(j0//64);parts.append(part)
     buf+='set_option maxHeartbeats 1500000 in\ndef '+part+' : ZP := '+listz(list(values)[j0:j0+64])+'\n'
    buf+='def '+key+' : ZP := List.flatten ['+','.join(parts)+']\n'
  buf+=f'''
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem projectiveProductCertificate :
    check {p} diagonal projectiveBezout projectiveInverse projectiveCorrection projectiveNumerators {base} = true := by decide

theorem entire_projective_product_isUnit :
    IsUnit (projectiveNumerators.map (fun f => IntegerPolyRootReplay.eval f
      (AdjoinRoot.root (IntegerPolyRootReplay.eval diagonal (X:(ZMod {p})[X]))))).prod :=
  on_entire_fibre {p} diagonal projectiveBezout projectiveInverse projectiveCorrection projectiveNumerators
    projectiveProductCertificate (by decide)

end {ns}
'''
  (out/f'SDIRK8Projective{N}Numerators.lean').write_text(buf)
  print('literal',u,len(rs),'numerators; product degree',W.degree(),'; inverse degree',b.degree(),'; identity correction degree',j.degree(),'; source bytes',len(buf.encode()))
 phase(u,p,got)
for u in (1,2):generate(u)
