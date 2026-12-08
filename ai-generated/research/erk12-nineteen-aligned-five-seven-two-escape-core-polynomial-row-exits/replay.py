from itertools import combinations,permutations

def need(v,label):
    if not bool(v):raise RuntimeError(label)
def D(X):return 132*X**5-330*X**4+300*X**3-120*X*X+20*X-1
p=113
roots=[x for x in range(p) if D(x)%p==0]
need(132%p and roots==[7,21,57,93,107] and all(x not in [0,1] for x in roots),'simple full fixed split')
# Quadratic denominator may include reflected origin 1.
prods=[1,1,1];n=0
for aa,bb in combinations(roots+[1],2):
    S,R=aa+bb,aa*bb
    for q,a in permutations([x for x in roots if x not in [aa,bb]],2):
        vals=[3*q*q-4*q*S+6*R,
              a*q*q-a*q*S+2*a*R-q*R,
              R*(q-a)*(q*q-2*q*S+4*R)]
        for i,v in enumerate(vals):
            need(v%p,'quadratic matched gate')
            prods[i]=prods[i]*v%p
        n+=1
need(n==120 and prods==[103,102,99],'complete quadratic divisor gates')
print('quadratic fixed divisor incl endpoint: all120 gates',prods)
# Two paired cubic supports: paid reverse chronological possibilities.
pp=[1,1,1];counts=[0,0,0]
for t,q in permutations(roots,2):
    v=q-2*t
    need(v%p,'terminal fixed ratio veto')
    pp[0]=pp[0]*v%p;counts[0]+=1
for t,u,q in permutations(roots,3):
    v=3*q*q-4*q*(u+t)+6*u*t
    need(v%p,'matched raw active ratio veto')
    pp[1]=pp[1]*v%p;counts[1]+=1
for t,u,q,a in permutations(roots,4):
    v=t*q*u+((t-q)*(q-2*u)-q*u)*a
    need(v%p,'second raw-active/quiet-paired veto')
    pp[2]=pp[2]*v%p;counts[2]+=1
need(counts==[20,60,120] and pp==[57,83,4],'complete paired-cubic gates')
print('paired cubic fixed labels: all20/60/120 gates',pp)
