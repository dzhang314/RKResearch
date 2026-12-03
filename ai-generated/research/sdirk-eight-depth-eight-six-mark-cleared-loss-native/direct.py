"""Exact independent differentiated-free clock checks in a free terminal moment algebra."""
from math import comb
from hashlib import sha256
from itertools import combinations
from flint import fmpz_mpoly_ctx

K=fmpz_mpoly_ctx.get(('g','a','b','c','d','e','h','y','z'));g,a,b,c,d,e,h,y,z=K.gens()
T=[h,a,b,c,d,e]
# The jth divided-power reflected input corresponds to (N+g)^j.
start=[sum(comb(j,k)*g**(j-k)*T[k] for k in range(j+1)) for j in range(6)]

def read(word):
    v=start[:]
    for op in word:
        if op=='I':continue
        if op=='N':v=[v[j+1]-g*v[j] for j in range(len(v)-1)]
        else:v=[(1-op)*v[j]-(j+1)*v[j+1] for j in range(len(v)-1)]
    return v[0]

def w(sub):
    return read([sub.get(i,'N') for i in range(5)])

for n,v in enumerate(T):assert read('N'*n)==v
S=a*d*d-2*b*c*d+c**3
R=-c*d*d+2*g*c*c*d+2*g*g*c**3-3*g*g*b*c*d-4*g*b*d*d
hashes=[];checked={}
for i,j in combinations(range(4),2):
    u=w({i:0});v=w({j:0})
    M=w({i:0,j:0});X=w({i:'I',j:0});Y=w({i:0,j:'I'})
    assert w({i:y})==u-y*d and w({j:z})==v-z*d
    assert w({i:y,j:z})==M-y*X-z*Y+y*z*c
    Kij=d*d*M-d*(u*X+v*Y)+u*v*c
    rhs=(4-j)*(g*g*R+(2-i)*g**4*S)
    diff=Kij-rhs
    assert all(k[5]>=1 for k in diff.to_dict())
    assert Kij.subs({'e':0})==rhs
    assert len(Kij.to_dict())>0
    hashes.append(repr(sorted((k,int(v)) for k,v in Kij.to_dict().items())))
    checked[i,j]=(4-j,2-i)
for q in range(4):
    i,j,k=[i for i in range(4) if i!=q]
    a0,b0=checked[i,j];a1,b1=checked[j,k]
    assert a0*a1*(b0-b1)!=0
print('all six tall moments and every individual/paired true clock contraction agree in the free original moment algebra')
print('six coefficientwise divisibilities by the final tall reading; four omitted-site cases have two independent rows, without dividing by any reading')
print('six unrestricted cleared clock-pair coefficient sets:',sha256((';'.join(hashes)+';').encode()).hexdigest())
