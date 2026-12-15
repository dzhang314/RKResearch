#!/usr/bin/env python3
"""Fixed-field prefix obstruction for five-clock, nowhere-zero strict SDIRK10."""
from itertools import product

P = 313

def div(a, b):
    return (a * pow(b % P, -1, P)) % P

def dot(a, b):
    return sum(x*y for x, y in zip(a, b)) % P

def solve(rows, rhs):
    a = [[v % P for v in r] + [s % P] for r, s in zip(rows, rhs)]
    for j in range(len(a)):
        i = next(i for i in range(j, len(a)) if a[i][j])
        a[j], a[i] = a[i], a[j]
        a[j] = [div(v, a[j][j]) for v in a[j]]
        for i in range(len(a)):
            if i != j:
                a[i] = [(v - a[i][j]*w) % P for v, w in zip(a[i], a[j])]
    return [r[-1] for r in a]

def nonsingular(rows):
    try:
        solve(rows, [0]*len(rows))
        return True
    except StopIteration:
        return False

def k(x):
    return (1 + 2*x - x*x) % P

def j3(x):
    return (div(x**4-1, 4) - x**3) % P

def e2(x, z):
    return [1, x, x*x % P, z]

half = div(1, 2)
gauss = sorted(div(t+1, 2) for t in range(P)
               if (63*t**5 - 70*t**3 + 15*t) % P == 0)
assert len(gauss) == 5 and all(c % P for c in gauss)
triples = [(a,b,c) for a,b,c in product(gauss,repeat=3)
           if len({a,b,c}) == 3]
assert not [(a,b,c) for a,b,c in triples if (4*a-b-c) % P == 0]
arithmetic = [(a,b,c) for a,b,c in triples if (2*b-a-c) % P == 0]
assert arithmetic == [(a,half,(1-a) % P) for a in gauss if a != half]
print('split Gauss clocks', gauss, '; no star, four centered arithmetic openings')

for gamma, _, _ in arithmetic:
    clocks = [(div(c,gamma)-1) % P for c in gauss]
    u = (div(half,gamma)-1) % P
    h = k(u)
    r = div(2*u*(3*u-2), -2+u+4*u*u-u**3)
    old_x = [0,u,2*u % P]
    old_z = [1,h,(k(2*u)+2*r*u) % P]
    assert all(old_z) and len(set(old_x)) == 3
    old_n = [[],[u],[(2*u-r) % P,r]]
    cubic_inputs = [[1,x,x*x] for x in old_x]
    f = solve(cubic_inputs,old_z)

    def low(x,z):
        return [x, div(z-k(x),2),
                div((x-1)*(z-k(x))+x*(div(z,h)-1),3), div(x*z,h)]

    def n_delta(x,z):
        o = low(x,z)
        return (o[3]-dot(f,o[:3])) % P

    slopes, duplicates, lifted, old_factor, fresh_coprime = 0,0,0,0,0
    for s in clocks:
        b0 = n_delta(s,0)
        b1 = (n_delta(s,1)-b0) % P
        zz = div(-b0,b1)
        slopes += 1
        if s in old_x:
            # Exact duplication follows from N Delta vanishing on the old
            # rows, not from merely seeing equal residues.
            assert zz == old_z[old_x.index(s)]
            duplicates += 1
            continue
        assert zz != 0 and n_delta(s,zz) == 0
        xs, zs = old_x+[s], old_z+[zz]
        E = [e2(x,z) for x,z in zip(xs,zs)]
        assert nonsingular(E)
        n4 = solve(list(map(list,zip(*cubic_inputs))),low(s,zz)[:3])
        nn = old_n+[n4]
        w1 = [x**3 % P for x in xs]
        w2 = [x*y % P for x,y in zip(xs,zs)]
        q = solve(E,[div(dot(n,w1)-j3(x),y) for n,x,y in zip(nn,xs,zs)])
        R = solve(E,[div(dot(n,w2),y) for n,y in zip(nn,zs)])
        lifted += 1

        def errors(t,a):
            n5 = solve(list(map(list,zip(*E))),low(t,a))
            return ((dot(n5,w1)-j3(t)-a*dot(q,e2(t,a))) % P,
                    (dot(n5,w2)-a*dot(R,e2(t,a))) % P)

        interpolation = [[z*z,z,1] for z in (0,1,2)]
        for t in clocks:
            vals = [errors(t,z) for z in (0,1,2)]
            A,B,C = solve(interpolation,[a for a,_ in vals])
            a,b,c = solve(interpolation,[b for _,b in vals])
            assert A and a  # unchanged actual degree for both equations
            if t in xs:
                y = zs[xs.index(t)]
                assert (A*y*y+B*y+C) % P == (a*y*y+b*y+c) % P == 0
                # After dividing both by the EXACT old factor Z-y, these
                # are the determinant of the two remaining linears.
                assert (A*(b+a*y)-a*(B+A*y)) % P
                old_factor += 1
            else:
                # Degree-two Sylvester matrix; coprimality at a fresh label.
                assert nonsingular([[A,B,C,0],[0,A,B,C],[a,b,c,0],[0,a,b,c]])
                fresh_coprime += 1
    assert (slopes,duplicates,lifted,old_factor,fresh_coprime) == (5,3,2,8,2)
    print('gamma residue',gamma,': 5 unit row4 slopes, 3 old rows, 2 lifted;',
          '8 exact old-factor gates, 2 coprime fresh gates')
