"""Enumerate the integer rank/count part of the zero-fit argument. No tableau search."""
from itertools import product

cases = set()
vectors = set()
# Inputs: f7=8; f8=9; fourth fit zero; strict growth; the established fifth floor.
for f4,f5,f6 in product(range(3,6),range(5,7),range(6,8)):
    if not f4 < f5 < f6 < 8: continue
    f = {4:f4,5:f5,6:f6,7:8,8:9}
    for n in range(6,12):
        # dim D(F8)=n-5; dim D(Fj)<= n-min(n,13-j).
        for d,m in product(range(3,10),range(2*n,24)):
            if d+m>23 or f4>d: continue
            if f4==d and f4<2+2: continue # F4=H is invariant, incoming Hermite.
            choices = [range(min(f[j], n-min(n,13-j))+1)
                       for j in (5,6,7)]
            for r5,r6,r7 in product(*choices):
                r = {4:0,5:r5,6:r6,7:r7,8:n-5}
                k = {j:f[j]-r[j] for j in f}
                if any(k[j]>k[j+1] or r[j]>r[j+1] for j in range(4,8)):
                    continue
                # Marking any signed fibre image in the Vandermonde kernel spans
                # another direction if nonzero: nonzero vectors have >=6 occupied
                # labels and a clock-invariant image would contain a one-site axis.
                if any(r[j]>0 and r[j+1]<=r[j] for j in range(4,8)):
                    continue
                if any(k[j]==k[j+1] and k[j]+(j+1)//2>f[j+1]
                       for j in range(4,8)):
                    continue
                if k[8]<d: continue # H is contained in the eighth kernel.
                cases.add((f4,f5,f6,8,9,n,m,d))
                vectors.add(tuple(k[j] for j in range(4,9)))
expected = {(3,5,7,8,9,9,m,d) for m,d in ((18,4),(18,5),(19,4))}
assert cases==expected and vectors=={(3,4,5,5,5)}
print("Only pure ranks (3,5,7,8,9) and fibre-kernel ranks (3,4,5,5,5).")
print("Nine numerical h labels; physical (h sites, blind axes):",
      sorted((q[-2],q[-1]) for q in cases))
