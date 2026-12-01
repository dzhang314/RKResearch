"""Continuous real no-go for both final truthful occurrences in the scoped splice."""
import argparse
from outer import build,interpolate
from small_guards import verified_remainder
from high_residue import verify_high

def verify_projected(R,A,B):
    return verify_high(verified_remainder(R,A,B),A,B)

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--workers',type=int,default=4,help='0 is the sequential replay')
    args=parser.parse_args()
    assert 0<=args.workers<=4
    A,B,_=build()
    verify_projected(interpolate(A,B,args.workers),A,B)
