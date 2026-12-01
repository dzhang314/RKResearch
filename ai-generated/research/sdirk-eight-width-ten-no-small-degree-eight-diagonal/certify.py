from inputs import make
from arithmetic import *
from bounded import run as bounded
def main():
 W=make()
 with tempfile.TemporaryDirectory()as tmp:
  for p in PRIMES:
   L=build(tmp);run(W,p,L,'--saved-sections'not in sys.argv)
 bounded()
if __name__=='__main__':main()
