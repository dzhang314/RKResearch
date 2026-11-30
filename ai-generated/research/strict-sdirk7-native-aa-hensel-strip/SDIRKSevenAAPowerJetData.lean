module
public import SDIRKSevenAAPowerJetProgram
public import SDIRKSevenAAHensel1Data
public import SDIRKSevenAAHensel4Data
public import SDIRKSevenAAHensel0Data

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

def hensel1Passed : Bool := powerReceipts2 (powerRel 4 0 hensel1NegLower) false 1
def hensel4Passed : Bool := powerReceipts2 (powerRel 3 0 hensel4NegLower) true 4
def hensel0Passed : Bool := powerReceipts4 (powerRel 38 2 hensel0NegLower) false 0

end RKResearch.Certified.MixedResidue.AAFour
end
