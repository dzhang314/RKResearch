"""Original-integer cofactor and common-root certificates for the two off-centre covers."""
import argparse
import json
import gzip
import io
from functools import reduce
from itertools import combinations
from math import factorial, lcm
from pathlib import Path

from flint import fmpq_poly as Q, fmpz_mpoly_ctx as Ctx, fmpz_poly as Z

C = Ctx.get(('g', 'v'))
g, v = C.gens()
words = ('NNN', 'NN', 'CNN', 'NCN')


def head(t):
    return [2*g*g*t*t*(t-1), -2*g*t*(2*t-1)*(t-2), 2*(t-1)**2*(t-2)]


def row(t, word):
    f = head(t)
    for op in word:
        new = [C.constant(0)]*(len(f)+1)
        for i, a in enumerate(f):
            if op == 'N':
                new[i] -= g*a
                new[i+1] += a
            else:
                new[i+1] += (i+1)*a
        f = new
    return [sum(a*(40320//factorial(i+j+1)) for i, a in enumerate(f)) for j in range(3)]


def determinant(rows):
    s, t, u = rows
    return sum(s[i]*(t[(i+1)%3]*u[(i+2)%3]-t[(i+2)%3]*u[(i+1)%3]) for i in range(3))


def uni(p, axis):
    assert p.degrees()[1-axis] <= 0
    return Z([p.to_dict().get((0,i) if axis else (i,0), 0) for i in range(p.degrees()[axis]+1)])


def norm(p):
    return p.content() if p.leading_coefficient() > 0 else -p.content()


def primitive(p):
    c = norm(p)
    return p//c, int(c)


def packed(p):
    return list(map(int, p))


def grid(p):
    d = p.to_dict()
    return [[int(d.get((i,j),0)) for j in range(p.degrees()[1]+1)] for i in range(p.degrees()[0]+1)]


def combine(inputs, target):
    assert reduce(lambda a,b:a.gcd(b),inputs)==target
    d = Q(inputs[0])
    co = [Q(1)]
    for p in inputs[1:]:
        d,s,t = d.xgcd(Q(p))
        co = [z*s for z in co]+[t]
    assert d.degree()==target.degree()
    co = [z*(Q(target).leading_coefficient()/d.leading_coefficient()) for z in co]
    scale = lcm(*(int(z.denom()) for z in co))
    co = [(z*scale).numer() for z in co]
    assert sum(p*t for p,t in zip(inputs,co)) == scale*target and scale>0
    return {'scale':scale,'coeff':[packed(z) for z in co],'target':packed(target)}


def main():
    ap=argparse.ArgumentParser();ap.add_argument('--emit',action='store_true');args=ap.parse_args()
    rows=[row(v,w) for w in words]
    raw=[determinant(z) for z in combinations(rows,3)]
    items=[]; minors=[]
    for p in raw:
        power=min(i for (i,j) in p.to_dict())
        m=p//g**power
        c=int(m.content())*(1 if m.leading_coefficient()>0 else -1)
        m=m//c
        assert p==c*g**power*m and m.degrees()==(9,9)
        minors.append(m);items.append({'scale':c,'power':int(power),'polynomial':grid(m)})
    rg=[primitive(uni(minors[0].resultant(h,1),0)) for h in minors[1:]]
    c3=Ctx.get(('g','v','u'))
    def lift(p,head_side):
        return c3.from_dict({((i,0,j) if head_side else (i,j,0)):z for (i,j),z in p.to_dict().items()})
    md=[sum(lift(a,False)*lift(b,True) for a,b in zip(r,head(v))) for r in rows[:2]]
    triple=md[0].resultant(md[1],2)
    assert all(k==0 for (i,j,k) in triple.to_dict())
    t=C.from_dict({(i,j):z for (i,j,k),z in triple.to_dict().items()})
    assert t.degrees()==(31,18)
    rg.append(primitive(uni(minors[0].resultant(t,1),0)))
    vals=[p for p,c in rg]
    end=combine(vals,Z([0,1])**17)
    print('original long words',','.join(words),'; four full primitive cofactor bidegrees', [u.degrees() for u in minors],'; removed g-powers', [d['power'] for d in items])
    print('short-ratio resultant T bidegree in (g,v)',t.degrees(),'; original padded v-resultant g-degrees',[p.degree() for p in vals])
    print('gcd of first three after integer contents: degree',reduce(lambda a,b:a.gcd(b),vals[:3]).degree(),'; gcd of all four: g^17')
    print('single positive integer Bezout scale bits',end['scale'].bit_length(),'; multiplier degrees',[len(x)-1 for x in end['coeff']],'; all coefficients re-expanded.')
    tape={'minors':items,'T':grid(t),'inG':[[c,packed(p)] for p,c in rg],'bezout':end}
    path=Path(__file__).with_name('original.json.gz');data=(json.dumps(tape,sort_keys=True,separators=(',',':'))+'\n').encode()
    buf=io.BytesIO()
    with gzip.GzipFile(filename='',fileobj=buf,mode='wb',mtime=0,compresslevel=9) as out:out.write(data)
    if args.emit:path.write_bytes(buf.getvalue())
    else:assert gzip.decompress(path.read_bytes())==data


if __name__=='__main__':
    main()
