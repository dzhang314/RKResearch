from itertools import product
from sys import argv
direct=argv[1]=="direct"
# Literal terminal + an initial triple of numerical labels, here with
# two actually exterior slots. Enumerate late slots under only the
# physical 'no proper completion through x,y' lemma; the head count
# in the unused suffix is irrelevant.
def repeats(seq):
    if direct:return sum(1 for k,x in enumerate(seq) if x in seq[:k])
    return len(seq)-len(set(seq))
M={}
for initial_exterior_count,extra in ((3,0),(3,1),(2,0),(2,1),(2,2)):
    prior=[0]+list(range(1,1+initial_exterior_count))
    choices=tuple(prior)+(4,5)
    assert len(set(choices))==len(choices)
    count=0
    for u in product(choices,repeat=extra):
        if len(u)==2: # i=12 single return: physical first-two proper-repeat gates
            prefix=list(prior)
            fail=False
            for x in u:
                if x in prefix and (x!=0 or prefix.count(0)>1):fail=True
                prefix.append(x)
            if fail:continue
        assert repeats(prior+list(u))<=1
        count+=1
    M[initial_exterior_count,extra]=count
assert M=={(3,0):1,(3,1):6,(2,0):1,(2,1):5,(2,2):6}
print("Five late physical layouts, with at most one actual nonshared repeated pair after the paid proper-repeat screen.")
print("Two distinct proper headed pairs remain possible as labels but cannot both require a late signed split.")
