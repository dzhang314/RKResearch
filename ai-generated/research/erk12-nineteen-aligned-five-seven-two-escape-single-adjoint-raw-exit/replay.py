from itertools import permutations
def need(v,label):
    if not bool(v):raise RuntimeError(label)
def D5(x):return 132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
p=113
roots=[x for x in range(p) if D5(x)%p==0]
need(roots==[7,21,57,93,107] and 132%p and all(x not in [0,1] for x in roots),'complete fixed simple split')
need(2*57%p==1,'midpoint residue')
prod=1;count=0
for y,x in permutations(roots+[1],2):
    if (y,x)==(57,1):continue
    v=(x-2*y)%p
    need(v,'nonexceptional fixed twice ratio')
    prod=prod*v%p;count+=1
need(count==29 and prod==21,'complete fixed ratio-two gate')
print('fixed reflected labels: only midpoint to endpoint can double; all29 other pairs product21 mod113')
