from sys import argv
mode=argv[1]
assert mode in ("fast","direct")
if mode=="fast":
    cases=[(n,20-2*n,7-(20-2*n)) for n in (8,9,10)]
else:
    cases=[]
    for n in (8,9,10):
        js=[j for j in range(21) if 2*n+j<=20]
        cases.append((n,max(js),min(7-j for j in js)))
assert cases==[(8,4,3),(9,2,5),(10,0,7)]
ghost=0; trace=[]
for k in range(2,6):
    clean=4-ghost
    overlap=7-clean
    assert overlap>=k+1
    ghost=k-1
    trace.append((k,clean,overlap,ghost))
assert ghost==4 and ghost-3==1
print("Dirty labels, nondirty physical capacity, weighted overlap:",cases)
print("Successive pure grade, prior clean cap, dirty weighted labels, new ghost floor:",trace)
print("Tight nonterminal all-zero-pool cases excluded by the causal projection plus raw count.")
