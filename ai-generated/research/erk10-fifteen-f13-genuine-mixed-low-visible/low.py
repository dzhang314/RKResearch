#!/usr/bin/env python3
"""Exact scalar and cofactor receipts when at most seven nonzero high labels remain."""
from scalars import *
from itertools import combinations
def main():
 assert not quads(5)
 print('anchored five-high-label meshes',len(quads(5)))
 W=quads(6)
 assert len(W)==1
 W=W[0]; C=tuple(x for x in W if x);L={x:I(W[x]*Hprime(C,x))for x in C}
 r=sum(W[x]*l*l*I(x)for x,l in L.items())%p
 assert r==7
 print('six-label marked square residue',r)
 Ws=quads(7); ls,more=leak_seven(Ws)
 ans=[sum(W[x]*l*l*I(x)for x,l in L.items())%p for W,L in zip(Ws,ls)]
 assert ans==[2,1,3,6,2,2,2,2,8]
 print('seven-label marked square residues',ans)
if __name__=='__main__':main()
