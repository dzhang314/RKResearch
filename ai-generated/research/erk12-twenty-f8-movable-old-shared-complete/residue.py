"""Small cold replay of all 58 exact residue fields and original ordered stages."""
from outer import build
from high_residue import fixture,verify_residue

if __name__=='__main__':
    A,B,_=build()
    verify_residue(fixture(),A,B)
