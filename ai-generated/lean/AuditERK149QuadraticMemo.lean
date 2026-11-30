module

public import RKCert.ReviewedNative.ERK149QuadraticMemoChecks

@[expose] public section

open RKResearch.Certified.ERK149QuadraticMemo
#check @orderNine
#check @failedDefect
#check exactOverReal
#print axioms orderNine
#print axioms failedDefect
#print axioms exactOverReal
