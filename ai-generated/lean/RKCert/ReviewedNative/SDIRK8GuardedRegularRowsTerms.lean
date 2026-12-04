module

public import RKCert.ReviewedNative.ScalarFibreGuardedVector

@[expose] public section
namespace RKResearch.Certified.Graded.ScalarFibreReduction.Guarded.RegularRows
def tN : Term 2:=(.mul (.var 0) (.var 1))
def hN : Term 2:=(.sub (.var 0) (.var 1))
def betaN : Term 1:=(.sub (.add (.const 1) (.mul (.const 2) (.var 0))) (.mul (.var 0) (.var 0)))
def slopeN : Term 1:=(.sub (.mul (.const 3) (.var 0)) (.const 2))
def feedN : Term 2:=(.sub (.mul (.const 4) (.var 0)) (.mul (.var 1) (.sub (.const 2) (.var 0))))
def adjN : Term 3:=(.mul (.mul (.const 2) (.var 1)) (.var 0))
def adjD : Term 3:=(.var 2)
def divisorN : Term 5:=(.sub (.mul (.sub (.mul (.const 2) (.var 1)) (.var 0)) (.sub (.mul (.const 4) (.var 0)) (.mul (.mul (.const 2) (.var 3)) (.add (.sub (.mul (.const 2) (.var 4)) (.mul (.const 2) (.var 1))) (.var 2))))) (.mul (.sub (.sub (.mul (.const 8) (.var 1)) (.var 2)) (.mul (.const 2) (.var 0))) (.sub (.mul (.const 2) (.var 0)) (.mul (.var 3) (.sub (.mul (.const 2) (.var 4)) (.var 1))))))
def fhN : Term 3:=(.mul (.var 0) (.add (.sub (.sub (.mul (.var 1) (.mul (.var 2) (.var 2))) (.mul (.var 2) (.var 2))) (.mul (.mul (.const 2) (.var 2)) (.var 0))) (.mul (.var 0) (.var 0))))
def m31N : Term 5:=(.mul (.sub (.const 0) (.sub (.sub (.mul (.const 8) (.var 3)) (.var 1)) (.mul (.const 2) (.var 2)))) (.var 0))
def m31D : Term 5:=(.mul (.var 3) (.var 4))
def m32N : Term 4:=(.mul (.sub (.mul (.const 2) (.var 2)) (.var 1)) (.var 0))
def m32D : Term 4:=(.mul (.var 2) (.var 3))
def m20N : Term 2:=(.sub (.mul (.const 2) (.var 1)) (.var 0))
def m30N : Term 3:=(.sub (.sub (.var 1) (.var 2)) (.var 0))

end RKResearch.Certified.Graded.ScalarFibreReduction.Guarded.RegularRows
