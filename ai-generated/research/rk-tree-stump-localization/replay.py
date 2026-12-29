"""Exact verification of whole-tableau localization and semilocal CRT completion."""
from fractions import Fraction
from itertools import product
from math import gcd, prod
from pathlib import Path
import sys
import numpy as np
from sympy import Matrix, factorint
from sympy.ntheory.modular import crt
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"rk-tree-stump-finite-fields"))
from replay import trees_through, Field, extend_basis
from ring_replay import weights


def coefficients(u,D):
    # Coefficients in ascending order of X, in Z.
    co=[1]
    for d in range(D+1):
        a=u**d
        out=[0]*(len(co)+1)
        for j,c in enumerate(co):
            out[j]-=a*c
            out[j+1]+=c
        co=out
    return co


def retained_modulus(n,u):
    return prod(p**e for p,e in factorint(n).items() if u%p)


def localization_checks():
    count=0
    # Direct denominator-cleared identity on every grade, over Z/n,
    # including zero divisors and nonunits.
    for n in range(2,66):
        for u in range(n):
            for D in range(10):
                co=coefficients(u,D)
                for d in range(D+1):
                    assert sum(c*pow(u,d*k,n) for k,c in enumerate(co))%n==0
                    count+=1
    return count


def tableau_checks():
    T,sizes=trees_through(5)
    count=0
    A=np.array([[2,3,-1],[4,0,7],[1,-2,5]],dtype=np.int64)
    b=np.array([4,-7,2],dtype=np.int64)
    for n in range(2,80):
        for u in range(1,n):
            m=retained_modulus(n,u)
            if m<=1:
                continue
            co=coefficients(u,4)
            iv=pow(u,-1,m)
            # Work in Z/m, which is localization of Z/n at powers of u.
            left=(co[0]%m)*(b@weights(iv*A,T,m))%m
            right=np.zeros(len(T),dtype=np.int64)
            # Every term on the right comes from a tableau over Z/n.
            for j,c in enumerate(co[1:]):
                right=(right+int(c%m)*(b@weights(pow(u,j,m)*A,T,m)))%m
            assert np.array_equal(left,(-right)%m)
            count+=len(T)
    # Independent rational check with nontrivial denominator in b.
    for u in range(1,15):
        co=coefficients(u,4)
        for d in range(5):
            assert Fraction(co[0],5*u**d)==-sum(
                Fraction(co[j+1]*u**(j*d),5) for j in range(5))
            count+=1
    return count


def semilocal(n,p):
    primes=sorted(factorint(n))
    assert min(primes)>=p
    T,sizes=trees_through(p)
    A=np.zeros((1,1),dtype=np.int64)
    candidate_counts=[]
    for d in range(2,p+1):
        prev=sum(s<d for s in sizes)
        curr=sum(s<=d for s in sizes)
        old=weights(A,T[:curr],n)
        # Independent bases mod each maximal ideal; deliberately choose
        # distinct field-node enumerations to exercise simultaneous lifting.
        z_by_prime=[]
        for k,q in enumerate(primes):
            F=Field(q)
            old_q=old%q
            rows=[]
            for row in old_q:
                assert extend_basis(F,rows,row)
            taps=[]
            for t in T[:curr]:
                multiplicities=np.zeros(prev,dtype=np.int64)
                for i in t:
                    multiplicities[i]+=1
                z=(multiplicities+k)%q
                row=np.ones(curr,dtype=np.int64)
                for j,v in enumerate(T[:curr]):
                    for i in v:
                        row[j]=F.mul[row[j],z[i]]
                if extend_basis(F,rows,row):
                    taps.append(z)
                if len(rows)==curr:
                    break
            assert len(taps)==curr-prev
            z_by_prime.append(taps)
        diff=sum(1 for a in range(curr-prev)
                 if any(not np.array_equal(z_by_prime[0][a],b[a])
                        for b in z_by_prime[1:]))
        candidate_counts.append(diff)
        inv=Matrix(old[:,:prev].T.tolist()).inv_mod(n)
        new=[]
        for a in range(curr-prev):
            z=[int(crt(primes,[int(Z[a][j]) for Z in z_by_prime])[0])
               for j in range(prev)]
            row=np.array([int(x%n) for x in inv*Matrix(z)],dtype=np.int64)
            assert np.array_equal((row@old[:,:prev])%n,np.array(z)%n)
            new.append(row)
        B=np.zeros((curr,curr),dtype=np.int64)
        B[:prev,:prev]=A
        B[prev:,:prev]=np.stack(new)
        A=B
        V=weights(A,T[:curr],n)
        for q in primes:
            Field(q).inverse(V%q)
    # Verify every prescribed common diagonal has a unit determinant.
    for a in range(n):
        B=A.copy()
        np.fill_diagonal(B,a)
        V=weights(B,T,n)
        for q in primes:
            Field(q).inverse(V%q)
    return len(A),candidate_counts


if __name__=='__main__':
    print("Denominator-cleared geometric identities:",localization_checks())
    print("Localized actual tableaux and rational coefficients:",tableau_checks())
    assert all(prod(x-i for i in range(4))%8==0 for x in range(8))
    print("Z/8 residue-field negative control: all eight scalar identities verified.")
    for n,p in [(25,5),(35,5),(49,6),(55,5),(125,5)]:
        s,counts=semilocal(n,p)
        print(f"Z/{n}, p={p}: {s} stages; distinct residue choices {counts}; all {n} diagonal shifts invertible.")
