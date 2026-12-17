#!/usr/bin/env python3
"""Fixed unit among seeded uniform ingress knots, including numerical-zero raws."""
from hashlib import sha256
from pathlib import Path
from sys import argv
assert __debug__ and len(argv)==2
provider=Path(argv[1]).resolve()
p0=provider.with_name("dirk14-seven-shared-both-six-replay.py")
assert sha256(provider.read_bytes()).hexdigest()=="10efb6b95b9af45c7a08ac6b620189f644edcb0e98e729c1c1336b2a106ee567"
assert sha256(provider.with_name("dirk14-external-clock-replay.py").read_bytes()).hexdigest()==(
    "96a5b69898425c135b2d9c89cff5ae32b8a31eb47c92bf5c29872006259e509d")
raw=p0.read_bytes()
assert sha256(raw).hexdigest()=="fb388e66425998037e2b289baee27f0ae2ca8d9a55bf4e44898195a26a7775b8"
holder=raw.decode()
marker="source=source.decode()\n"
patch=r"""
marker="    def check_physical_fifteen_profiles(run_both,run_five,late_one_active_receipts):\n"
front,tail=source.split(marker)
def rp(a,b):
    global tail
    assert tail.count(a)==1,a
    tail=tail.replace(a,b)
rp("actual_four,_,_=_shared_actual_four(p,S,inv,ev,card)",
   "actual_four,_,_=_shared_actual_four(p,[1,*S],inv,ev,card)")
rp("        for X in permutations(S,5):\n            r,s,w,x,y=X\n            aa,=set(S)-set(X)",
   "        for X in (X for X in permutations([1,*S],5) if 1 in X):\n"
   "            r,s,w,x,y=X\n            aa=min(set(S)-set(X))")
rp("        assert clock==57393 and scalar_guards==[79110,79110,38942,79110,79110]\n",
   "        assert clock==57393 and scalar_guards==[11877,11877,9945,11877,11877]\n")
rp("            assert uniform_count==[720] and uniform_units==[13439,37925,40197]\n",
   "            assert uniform_count==[1800] and uniform_units==[7931,43839,55024]\n")
rp("        if run_uniform:\n            assert five_units==[4609,20377,33433,1,1,99990]\n",
   "        if run_uniform:\n            assert five_units==[76679,43931,84869,1,1,99385]\n")
source=front+marker+tail
"""
assert holder.count(marker)==1
holder=holder.replace(marker,marker+patch)
assert holder.count("if X[:3] not in zero_triples:")==holder.count("if X[:4] not in zero_quads:")==1
holder=holder.replace("if X[:3] not in zero_triples:", "if 1 in X[:3] and X[:3] not in zero_triples:")
holder=holder.replace("if X[:4] not in zero_quads:", "if 1 in X[:4] and X[:4] not in zero_quads:")
begin=holder.index('report="""');end=holder.index('"""',begin+10)+3
holder=holder[:begin]+'''report="""            assert len(zero_triples)==90 and len(zero_quads)==480
            assert zero_two==[37607,37607,71373,54894,91802]
            assert zero_three==[96690,100674,77778,87184] and zero_four==53126
            print("mixed unit numerical-zero:",p,[len(zero_triples),len(zero_quads)],zero_two,zero_three,zero_four)
"""
'''+holder[end:]
argv[:]=[str(p0),str(provider)]
exec(compile(holder,"<pinned uniform observer>","exec"),{"__name__":"__main__"})
