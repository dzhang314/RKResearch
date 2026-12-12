from pathlib import Path
from hashlib import sha256

old=Path(__file__).resolve().parent.parent/"erk12-nineteen-aligned-five-seven-two-escape-core-complementary-nonzero-origin-fit-raw-seven-distinct-mixed-exit"/'replay.py'
data=old.read_bytes()
assert sha256(data).hexdigest()=="5709161eb399d62a7ce4e12430ddb382148358ea53fb5bdbf2ded699398d7293"
src=data.decode()
marker="  qd,hh,ee,q2=[at(w,2,a0,b0)[0]for w in(aa,hn,en,qn)]"
replacement="  def direct_scalar(poly):\n   return sum((F(mr(c))*ts**i*a0**j*b0**l\n       for (i,j,l,unused),c in poly.to_dict().items()),F(0))\n  def clock_horner(poly):\n   vals=[F(0)for _ in range(poly.degrees()[2]+1)]\n   for (i,j,l,q),c in poly.to_dict().items():\n    assert q==0\n    vals[l]+=F(mr(c))*ts**i*a0**j\n   ans=F(0)\n   for u in reversed(vals):ans=ans*b0+u\n   return ans,vals[0]\n  mixed_polys=(aa,hn,en,qn)\n  qd,hh,ee,q2=[direct_scalar(w)for w in mixed_polys]\n  horner=[clock_horner(w)for w in mixed_polys]\n  assert (qd,hh,ee,q2)==tuple(a for a,b in horner)\n  assert (qd,hh,ee,q2)==tuple(at(w,3,a0,b0)[0]for w in mixed_polys)\n  old_constant=tuple(b for a,b in horner)\n  assert old_constant==tuple(at(w,2,a0,b0)[0]for w in mixed_polys)\n  counts_eval[lab]=counts_eval.get(lab,0)+fi.degree()\n  for j,(oldv,newv) in enumerate(zip(old_constant,(qd,hh,ee,q2))):\n   if oldv!=newv:changed_eval[j]+=fi.degree()\n  v8=direct_scalar(vn)/direct_scalar(vd)\n  ss,pp=ee/qd,hh/qd\n  qq=q2/qd\n  assert qq==4-2*ss+pp\n  assert v8!=0 and v8==b0*b0*(2-b0)-4*(b0-1)*(b0*b0-ss*b0+pp)/qq"
assert src.count(marker)==1 and src.count('counts={}\n')==1
src=src.replace(marker,replacement).replace('counts={}\n','counts={}\ncounts_eval={};changed_eval=[0,0,0,0]\n')
exec(compile(src+'\n'+"assert counts_eval=={38:38,59:59}\nassert changed_eval==[97,97,97,97]\nprint('Direct and Horner b substitution agree: 38 + 59 slots; all four corrected values differ in all 97.',flush=True)\n",str(old),'exec'),{'__name__':'__main__'})
