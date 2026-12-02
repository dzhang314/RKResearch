"""Decode the original 13-stage archive independently of the graded-bank code.
All comparisons are coefficient identities over Q[q,z]/(D8,C3). No FLINT,
approximate evaluation, order-condition surrogate, or matrix inverse is used.
"""
from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha256
import gzip
import json
import sys

if hasattr(sys, 'set_int_max_str_digits'):
    sys.set_int_max_str_digits(0)

class Tower:
    def __init__(self, d, c):
        self.d, self.c = map(tuple,(d,c))
        assert len(d)==9 and len(c)==4 and d[-1] and c[-1]
    @staticmethod
    def packed(dic):
        return {k:Q(v) for k,v in dic.items() if v}
    def coeff(self, rows):
        assert len(rows)==3 and all(1<=len(row)<=9 and row[0]>0 for row in rows)
        return self.packed({(i,j): Q(v,row[0]) for j,row in enumerate(rows) for i,v in enumerate(row[1:])})
    def atom(self, row):
        den,*rows=row
        return self.coeff([[den,*r] for r in rows])
    def sum(self,*args):
        ans={}
        for cnt in args:
            for k,x in cnt.items():
                ans[k]=ans.get(k,Q(0))+x
        return self.packed(ans)
    def scaled(self,k,x):
        return self.packed({d:k*t for d,t in x.items()})
    def mul(self,a,b):
        s={}
        for (i,j),x in a.items():
            for (i2,j2),v in b.items():
                k=(i+i2,j+j2)
                s[k]=s.get(k,Q(0))+x*v
        for dim,mod in ((0,self.d),(1,self.c)):
            d=len(mod)-1
            for grade in range(max((k[dim] for k in s),default=-1),d-1,-1):
                for key in [k for k in s if k[dim]==grade]:
                    v=s.pop(key)/mod[-1]
                    for w,m in enumerate(mod[:-1]):
                        g=list(key);g[dim]=grade-d+w;g=tuple(g)
                        s[g]=s.get(g,Q(0))-v*m
        return self.packed(s)

def main(archive,full,primitive):
    ar=json.loads(gzip.decompress(Path(archive).read_bytes()))
    data=gzip.decompress(Path(full).read_bytes()); f=json.loads(data)
    p=json.loads(gzip.decompress(Path(primitive).read_bytes()))
    assert sha256(data).hexdigest()==p['fullSHA256']
    assert f['D8']==ar['field'][0] and f['C3']==ar['field'][1]
    T=Tower(*ar['field']);zero={};one={(0,0):Q(1)};lin={(0,0):Q(2),(1,0):Q(7)}
    assert sum(Q(c)*Q(-2,7)**i for i,c in enumerate(T.d)) # no shared pole
    roles=f['roles'];atoms=[T.atom(x) for x in f['atoms']]
    shared=[atoms[i] for i in p['originalAtom']]
    vals=[T.scaled(Q(n,k),shared[i]) for i,n,k in p['share']]
    assert len(vals)==len(atoms)==641 and vals==atoms
    assert T.mul(lin,vals[roles['gamma']])==one
    assert vals[roles['zero']]==zero and vals[roles['one']]==one
    assert len(ar['N'])==len(roles['A'])==13
    for i,(row,orig) in enumerate(zip(roles['A'],ar['N'])):
        assert len(row)==len(orig)==13
        for j,(t,h) in enumerate(zip(row,orig)):
            assert T.mul(lin,vals[t])==T.sum(T.coeff(h),one if i==j else zero), ('matrix',i,j)
    assert [len(x) for x in ar['clock_blocks']]==[1,2,2,1,2,2,2,1]
    out=[];pairs=[];seed=[];normalized=[]
    for block,b in zip(ar['clock_blocks'],ar['b'],strict=True):
        assert len(block)==len(b)
        if len(b)==1:
            h,=map(T.coeff,block)
            normalized.append(h);seed.append(one);out.append(T.coeff(b[0]))
        else:
            base=len(out);prod,summ=map(T.coeff,block);x,y=map(T.coeff,b)
            pairs.append((base,prod,summ))
            out.append(T.sum(T.scaled(2,x),T.mul(summ,y)))
            s2p=T.sum(T.mul(summ,summ),T.scaled(-2,prod))
            out.append(T.sum(T.mul(summ,x),T.mul(s2p,y)))
            normalized.extend([zero,one]);seed.extend([one,zero])
    assert out==[vals[i] for i in roles['w']] and len(out)==13
    assert pairs==[(h,vals[i],vals[j]) for h,i,j in roles['pairs']]
    assert seed+[one]==[vals[i] for i in roles['unit']]==[vals[i] for i in roles['low']['1'][0]]
    for i,row in enumerate(ar['N']):
        assert T.sum(*(T.mul(T.coeff(t),v) for t,v in zip(row,seed)))==normalized[i]
    print('ordinary archive ↔ bank: all 641 scalar labels and (7q+2)γ=1 match exactly')
    print('all 169 graded-base entries give (7q+2)A=I+N in the primitive basis')
    print('all 13 original trace-weight coordinates, 5 quadratic products/sums and the physical seed match')
    print('all 13 row sums reconstruct the shifted coordinates; evaluation within each pair gives c=γ(1+h)')

if __name__=='__main__':
    main(*sys.argv[1:])
