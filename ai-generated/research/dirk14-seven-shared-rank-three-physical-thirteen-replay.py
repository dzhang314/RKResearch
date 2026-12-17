"""The extra distinct reflected-unit raw roles, using the pinned actual-six solver."""
from hashlib import sha256
from pathlib import Path
from subprocess import check_output
from sys import argv

assert __debug__ and len(argv)==2
path=Path(argv[1]).resolve()
repo=path.parents[2]
tracked=path.relative_to(repo).as_posix()
assert tracked=="ai-generated/research/dirk14-six-proper-current-repeat-replay.py"
blob=check_output(["git","-C",str(repo),"show",
                   "ef7d6bcc20395ec0b976e69673a1ec8114fc8015:"+tracked])
assert sha256(blob).hexdigest()=="10efb6b95b9af45c7a08ac6b620189f644edcb0e98e729c1c1336b2a106ee567"
source=blob.decode()
a=source.index("if '--physical-ten-second-proper-fifteen' in")
b=source.index("\n\nif {'--physical-ten-both-six-closure',",a)
g=source[a:b]

def rep(x,y):
    global g
    assert g.count(x)==1,x
    g=g.replace(x,y)

rep("for u,v,w,tau in permutations(S,4):","for u,v,w in permutations(S,3):\n            tau=1")
rep("for tau in S:\n            for U in combinations([x for x in S if x!=tau],3):",
    "for tau in (1,):\n            for U in combinations(S,3):")
rep("        assert len(after2)==360 and len(after3)==60\n"
    "        assert guard2==[80640,3770,53741,7037] and guard3==[99234,1]\n"
    "        assert [prod(after2)%p,prod(after3)%p]==[40922,17557]",
    "        assert len(after2)==120 and len(after3)==20\n"
    "        assert guard2==[12509,76390,65988,39675] and guard3==[80917,14176]\n"
    "        assert [prod(after2)%p,prod(after3)%p]==[23386,83001]")
start=g.index("            # A tied fourth seed")
stop=g.index("            tab=",start)
g=g[:start]+g[stop:]
rep("for tau in [y for y in S if y!=x]:","for tau in (1,):")
rep("        assert common==[28433,28433] and counts==[720,360,360,360,360]\n"
    "        assert products==[[39165,35317,92092],[31162,64075,743],[3815,97184,743],\n"
    "                          [73899,33925,23979],[73741,82399,24851]]",
    "        assert common==[28433,28433] and counts==[360,0,0,0,0]\n"
    "        assert products==[[95178,68765,46387]]+[[1,1,1]]*4")
g=g.replace("reverse first raw,","reflected unit first raw,")
argv[:]=[str(path),"--physical-ten-second-proper-fifteen"]
exec(compile(source[:a]+g+source[b:],str(path),"exec"),
     {"__file__":str(path),"__name__":"__main__"})
