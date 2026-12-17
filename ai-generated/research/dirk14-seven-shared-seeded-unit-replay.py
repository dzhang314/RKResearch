#!/usr/bin/env python3
"""Physical 14–19 seeded reflected unit: role-only adapter of two exact solvers."""
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from itertools import permutations
from pathlib import Path
from sys import argv

assert __debug__ and len(argv) == 3, "pass --early or --terminal and tracked current-repeat supplier"
mode, filename = argv[1:]
assert mode in {"--early", "--terminal"}
path = Path(filename).resolve()
blob = path.read_bytes()
assert sha256(blob).hexdigest() == "10efb6b95b9af45c7a08ac6b620189f644edcb0e98e729c1c1336b2a106ee567"
helper = path.with_name("dirk14-external-clock-replay.py")
assert sha256(helper.read_bytes()).hexdigest() == "96a5b69898425c135b2d9c89cff5ae32b8a31eb47c92bf5c29872006259e509d"
source = blob.decode()

def replace(text, old, new):
    assert text.count(old) == 1, old
    return text.replace(old, new)

def terminal_roles(proper):
    # Physical 14: five proper leading seeds and the next, omitted unit.
    for X in permutations(proper, 5):
        yield X, 1
    # Physical 15--19: one unit among the five; either missing proper seed.
    for U in permutations(proper, 4):
        omitted = [r for r in proper if r not in U]
        assert len(omitted) == 2
        for k in range(5):
            X = (*U[:k], 1, *U[k:])
            for r in omitted:
                yield X, r

if mode == "--early":
    i = source.index("if '--physical-ten-second-proper-fifteen' in")
    j = source.index("\n\nif {'--physical-ten-both-six-closure',", i)
    g = source[i:j]
    g = replace(g,"        actual_four,_,_=_shared_actual_four(p,S,iv,ev,card)",
                 "        S1=[1,*S]\n        actual_four,_,_=_shared_actual_four(p,S1,iv,ev,card)")
    g = replace(g,"for u,v in permutations(S,2):",
                 "for u,v in ((u,v) for u,v in permutations(S1,2) if 1 in (u,v)):")
    g = replace(g,"for U in combinations(S,3):",
                 "for U in ((1,*V) for V in combinations(S,2)):")
    g = replace(g,"        assert tie==[83775,8643,80917]",
                 "        assert tie==[13911,56177,95675]")
    g = replace(g,"for u,v,w,tau in permutations(S,4):",
                 "for u,v,w,tau in permutations(S1,4):\n            if 1 not in (u,v,w):\n                continue")
    g = replace(g,"for U in combinations([x for x in S if x!=tau],3):",
                 "for U in ((1,*V) for V in combinations([x for x in S if x!=tau],2)):")
    g = replace(g,"        assert len(after2)==360 and len(after3)==60\n"
                  "        assert guard2==[80640,3770,53741,7037] and guard3==[99234,1]\n"
                  "        assert [prod(after2)%p,prod(after3)%p]==[40922,17557]",
                  "        assert len(after2)==360 and len(after3)==60\n"
                  "        assert guard2==[75449,86130,40375,36020] and guard3==[16628,99030]\n"
                  "        assert [prod(after2)%p,prod(after3)%p]==[77396,54525]")
    g = replace(g,"for r,s,w,x in permutations(S,4):",
                 "for r,s,w,x in permutations(S1,4):\n            if 1 not in (r,s,w,x):\n                continue")
    g = replace(g,"for tau in [y for y in S if y!=x]:","for tau in [y for y in S1 if y!=x]:")
    g = replace(g,"        assert common==[28433,28433] and counts==[720,360,360,360,360]\n"
                  "        assert products==[[39165,35317,92092],[31162,64075,743],[3815,97184,743],\n"
                  "                          [73899,33925,23979],[73741,82399,24851]]",
                  "        assert common==[57996,57996] and counts==[1440,480,480,480,480]\n"
                  "        assert products==[[86742,18052,45508],[55005,91416,5848],[9537,60844,5848],\n"
                  "                          [5737,69149,81914],[76234,4026,51284]]")
    g = g.replace("proper seeds:", "nonzero seeds:")
    source = source[:i] + g + source[j:]
    selector = "--physical-ten-second-proper-fifteen"
else:
    source = replace(source,"        actual_four,_,_=_shared_actual_four(p,S,inv,ev,card)",
                            "        actual_four,_,_=_shared_actual_four(p,[1,*S],inv,ev,card)")
    source = replace(source,"        for X in permutations(S,5):\n            r,s,w,x,y=X\n"
                            "            aa,=set(S)-set(X)\n            a=1-aa\n            F,G,K,L=profile(*X)",
                            "        for X,aa in _terminal_roles(S):\n            r,s,w,x,y=X\n"
                            "            a=1-aa\n            F,G,K,L=profile(*X)")
    source = replace(source,"        assert clock==57393 and scalar_guards==[79110,79110,38942,79110,79110]",
                            "        assert clock==57393 and scalar_guards==[92696,92696,58500,92696,92696]")
    source = replace(source,"            assert scalar_guards==[79110,79110,38942,79110,79110]\n"
                            "            assert five_units==[4609,20377,33433,1,1,99990] and cut_guards==[13439,37925]\n"
                            "            assert cut_counts==[3600,720] and cut_products==[28671,41868]\n"
                            "            print('reverse-five ingress shared exact guards:',p,720,scalar_guards,five_units,cut_guards)",
                            "            assert scalar_guards==[92696,92696,58500,92696,92696]\n"
                            "            assert five_units==[50185,81790,87606,1,1,47248] and cut_guards==[60950,36976]\n"
                            "            assert cut_counts==[21600,4320] and cut_products==[54581,39204]\n"
                            "            print('reverse-five ingress shared exact guards:',p,4320,scalar_guards,five_units,cut_guards)")
    selector = "--six-proper-reverse-five-ingress"

saved = argv[:]
try:
    out = StringIO()
    argv[:] = [str(path), selector]
    with redirect_stdout(out):
        exec(compile(source, str(path), "exec"),
             {"__file__":str(path), "__name__":"__main__", "_terminal_roles":terminal_roles})
    lines = [line for line in out.getvalue().splitlines()
             if line.startswith(("reverse first raw,", "reverse-five ingress", "reverse-five first raw"))]
    assert len(lines) == (5 if mode == "--early" else 2)
    for line in lines:
        print("seeded unit 14--19:", line)
finally:
    argv[:] = saved
