module

public import RKCert.ReviewedNative.ScalarFibreGuardedVector

@[expose] public section
namespace RKResearch.Certified.Graded.ScalarFibreReduction.Guarded.LateRows
def yN : Term 2:=(.sub (.var 0) (.var 1))
def diffN : Term 2:=(.sub (.var 0) (.var 1))
def rN : Term 3:=(.sub (.const 0) (.add (.var 0) (.mul (.var 1) (.var 2))))
def cuN : Term 3:=(.mul (.const 2) (.sub (.mul (.add (.const 1) (.var 1)) (.var 0)) (.mul (.var 1) (.var 2))))
def cvN : Term 1:=(.mul (.sub (.const 0) (.const 3)) (.var 0))
def huN : Term 7:=(.add (.mul (.var 0) (.sub (.mul (.var 3) (.var 4)) (.mul (.var 5) (.var 6)))) (.mul (.mul (.var 2) (.var 3)) (.var 1)))
def hvN : Term 3:=(.mul (.var 0) (.sub (.var 1) (.mul (.const 2) (.var 2))))
def detN : Term 4:=(.sub (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
def fyN : Term 3:=(.mul (.var 0) (.add (.sub (.sub (.mul (.var 1) (.mul (.var 2) (.var 2))) (.mul (.var 2) (.var 2))) (.mul (.mul (.const 2) (.var 2)) (.var 0))) (.mul (.var 0) (.var 0))))
def rhsBaseN : Term 3:=(.mul (.mul (.var 1) (.var 2)) (.var 0))
def rhsN : Term 3:=(.mul (.mul (.var 1) (.sub (.var 0) (.var 2))) (.var 0))
def u5N : Term 5:=(.sub (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
def u5D : Term 5:=(.var 4)
def v5N : Term 5:=(.sub (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
def v5D : Term 5:=(.var 4)
def headN : Term 7:=(.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.sub (.mul (.mul (.var 3) (.sub (.var 1) (.var 4))) (.var 1)) (.mul (.var 2) (.add (.mul (.var 4) (.var 5)) (.mul (.mul (.const 2) (.var 4)) (.var 6))))))
def nextN : Term 7:=(.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.sub (.mul (.var 1) (.sub (.var 3) (.mul (.var 4) (.var 5)))) (.mul (.var 2) (.sub (.mul (.const 2) (.var 3)) (.mul (.var 6) (.var 5))))))
def m43N : Term 2:=(.var 0)
def m43D : Term 2:=(.var 1)
def m42N : Term 5:=(.sub (.sub (.var 0) (.mul (.var 2) (.var 3))) (.mul (.mul (.var 4) (.sub (.var 4) (.var 2))) (.var 1)))
def m42D : Term 5:=(.mul (.const 2) (.mul (.var 2) (.var 2)))
def m41N : Term 5:=(.sub (.sub (.var 0) (.mul (.mul (.const 2) (.var 4)) (.var 3))) (.mul (.var 1) (.var 2)))
def m41D : Term 5:=(.var 4)
def m40N : Term 4:=(.sub (.sub (.sub (.var 2) (.var 3)) (.var 1)) (.var 0))

end RKResearch.Certified.Graded.ScalarFibreReduction.Guarded.LateRows
