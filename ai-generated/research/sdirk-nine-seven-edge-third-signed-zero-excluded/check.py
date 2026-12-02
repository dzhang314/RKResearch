"""Pin the exhaustive true placement and its three independent exits."""
from hashlib import sha256
from pathlib import Path
import sys
base=Path(sys.argv[1])if len(sys.argv)>1 else Path(__file__).resolve().parent.parent
p='sdirk-nine-seven-edge-third-'
source='signed-zero-unique-sink-match'
def pin(name,want):
 h=sha256((base/(p+name)/'SHA256SUMS').read_bytes()).hexdigest()
 assert h==want,(name,h,want)
cases=[(2,'second','42cb62d438667207f5e5d23909ecffcdde553771728fc455b50bcb4809b126b8'),(4,'fourth','6c7354d72422754e6d24e203baaf3165e7cf70455bba63f629b28681b828c0e4'),(5,'fifth','8eaed5b9ad6d26f5daa9b7e3af36e5e27ae6777a47321bf6b06815252d2439a2')]
pin(source,'295d522f0cc470dbecb1123b1aa344d666d955077e1a767d2838fc78d70556b9')
assert {i for i,_,_ in cases}=={2,4,5} and len(cases)==3
for i,name,h in cases:pin(name+'-sink-match-excluded',h)
print('four manifests exact: the unique earlier mate must have height 2, 4 or 5, and all three actual placements are excluded on the signed-zero third-singleton chart')
