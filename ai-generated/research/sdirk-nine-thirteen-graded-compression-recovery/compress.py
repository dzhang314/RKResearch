"""Recover and check the shared rational representatives of all original dense roles.

Input is the byte-pinned public graded ledger. The only cancellations are
integer contents and positive rational denominators. No field operand or
tableau entry is ever divided out. All reduced identities are also checked
by the existing generic exact polynomial-window calculation.
"""
from pathlib import Path
from hashlib import sha256
from collections import defaultdict
from math import gcd,lcm
from fractions import Fraction as F
from functools import reduce
from types import SimpleNamespace
import gzip,json,sys

if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'sdirk-nine-thirteen-graded-ledger'))
from export import gate_bounds
OLD_SHA="1c5d2dec7e8eb5fe287a42032b6314cb8b5a84e56a204bc546eb79959d05349e"
COMMON=40320**2

def direction(a):
    den,*rows=a
    assert den>0 and len(rows)==3 and all(len(t)<=8 for t in rows)
    vec=tuple(c for row in rows for c in row+[0]*(8-len(row)))
    g=reduce(gcd,vec,0)
    if not g:return (0,)*24,F(1)
    if next(x for x in vec if x)<0:g=-g
    return tuple(x//g for x in vec),F(g,den)

def compress(src):
    raw=gzip.decompress(Path(src).read_bytes());assert sha256(raw).hexdigest()==OLD_SHA
    full=json.loads(raw)
    original=[];seen={};shares=[];units=[]
    for i,atom in enumerate(full['atoms']):
        d,s=direction(atom)
        if d not in seen:
            seen[d]=len(original);original.append(i);units.append(s)
        j=seen[d];q=s/units[j];shares.append([j,q.numerator,q.denominator])
    zero=shares[full['roles']['zero']][0]
    assert zero==172 and shares[full['roles']['zero']]==[172,1,1]
    rows=[];rowmap={};cases=[]
    for name,terms in full['raw']:
        by=defaultdict(F)
        for c,i,j in terms:
            a,x,y=shares[i];b,t,v=shares[j]
            if a==zero or b==zero:continue
            by[tuple(sorted((a,b)))]+=F(c*x*t,y*v)
        by={k:v for k,v in by.items() if v}
        if not by:
            cases.append([name,1,0,-1]);continue
        N=lcm(*(v.denominator for v in by.values()))
        ints=[(k,int(v*N))for k,v in sorted(by.items())]; m=reduce(gcd,(x for _,x in ints))
        if ints[0][1]<0:m=-m
        row=tuple((x//m,i,j)for (i,j),x in ints)
        if row not in rowmap:
            rowmap[row]=len(rows);rows.append(row)
        assert COMMON%N==0
        cases.append([name,N,m,rowmap[row]])
    rr=SimpleNamespace(tab=[full['atoms'][i]for i in original],gates=list(enumerate(rows)))
    gs,stats=gate_bounds(rr);windows=[[N,bits,k]for _,_,N,bits,k in gs]
    assert len(shares)==641 and len(original)==384 and sum(i<188 for i in original)==172
    assert len(cases)==2399 and sum(c[-1]<0 for c in cases)==676 and len(rows)==553
    assert sum(map(len,rows))==3029 and stats[0]==30154
    print('641 raw coefficients, 384 projective rational representatives, 172 pilot representatives; zero index',zero)
    print('2399 roles, 676 identically zero, 1723 nontrivial; 553 canonical equations, 3029 field products, 30154 integer products')
    print('largest common equation denominator exponent',max(N.bit_length() for N,_,_ in windows),'largest coefficient radix',stats[1])
    return dict(schema='sdirk9-recovered-primitive-scalar-ledger-v1',fullSHA256=OLD_SHA,originalAtom=original,share=shares,rows=rows,cases=cases,windows=windows)

def main(src,dst):
    a=compress(src)
    s=json.dumps(a,separators=(',',':')).encode()
    Path(dst).write_bytes(gzip.compress(s,compresslevel=7,mtime=0))
    print('uncompressed',len(s),sha256(s).hexdigest())
if __name__=='__main__':main(*sys.argv[1:])
