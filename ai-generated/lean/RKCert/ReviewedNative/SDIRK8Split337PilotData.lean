module

public import RKCert.ReviewedNative.SmallIntegerRootResidue
public import RKCert.ReviewedNative.SDIRK8Split337NormCircuit

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock.Split337.Pilot

open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

def opener : ZP := [164,15,324,1]
def inverse : ZP := [122,251,274]
def samples : Fin 7→ZP :=
  ![[152,35,300],[],[61,217,315],[292,114,45],[328,182,104],[78,61,223],[189,92,48]]
def quadratic : Fin 3→ZP := ![[2,81,300],[26,250,57],[104,178,98]]
def small : Expr→ZP := SmallResidue.compute 337 opener 3

def normRead : Expr :=
  Section3.normExpr (.atom (quadratic 0)) (.atom (quadratic 1)) (.atom (quadratic 2))
    (recoveredCoefficient (fun j=>.atom (samples j)))

end RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock.Split337.Pilot
