"""One proper-overlap retap guard: fixed supported-fifth p'(0)."""
from functools import cache
from hashlib import sha256
from pathlib import Path
import sys

shape,pair=map(Path,sys.argv[1:3])
sbytes,pbytes=shape.read_bytes(),pair.read_bytes()
assert sha256(sbytes).hexdigest()=="b5e3a7886d079ba701fb82f7d20d22250cb8120e918cd91a1ef90e497595c16f"
assert sha256(pbytes).hexdigest()=="c801e994a1bfda4847c6b78c4df16c583c367e77001855898821efaa7331e44c"
sys.argv=[str(pair),*sys.argv[3:]]
O={"__name__":"__main__","__file__":str(pair)}
exec(compile(pbytes,str(pair),"exec"),O)
p,I,hull=O["p"],O["inv"],O["hull"]
assert p==283

# The exact shared V2 scalar interpolation, not the origin-specific consumers.
i=sbytes.index(b"@cache\ndef p0")
j=sbytes.index(b"\ndef late",i)
exec(compile(sbytes[i:j],str(shape),"exec"))

assert O["receipt"]("proper overlap supported p derivative at origin",[
    ([(rr,None) for rr in O["roles"]],lambda rr,j:int(p0(rr).nth(0))%p),
])==[(30,33,0)]
