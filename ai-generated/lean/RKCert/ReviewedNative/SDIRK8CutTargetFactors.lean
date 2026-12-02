module

public import RKCert.ReviewedNative.IntegerPackedExprEquality
public import RKCert.ReviewedNative.SDIRK8DepthSevenRealDiagonals

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.PackedCuts
open RKResearch.Certified.IntegerPolyRootReplay RKResearch.Certified.IntegerPolyRootReplay.Packing

open RKCert.Portable.SDIRK8DepthSevenRealDiagonals

def fg : ZP := [0,1]
def fL : ZP := [-1,56,-1176,11760,-58800,141120,-141120,40320]

def radix : ℕ := 84162174424773976115855838126082058648805436845170781751972494449099714468753293153818664580441415219631727501698851483408310916002940861810045036330430093599283578738055113571066620126149163476340692027772502016

def powE (u : Expr) : ℕ→Expr
  | 0 => .atom [1]
  | j+1 => .times u (powE u j)

def productE : List (ZP×ℕ)→Expr
  | [] => .atom [1]
  | (p,j)::rs => .times (powE (.atom p) j) (productE rs)

def gate (unit : ℤ) (factors : List (ZP×ℕ)) := Expr.coeff unit (productE factors)

def retained : List ZP := [d5,d7,d9,d17,d24,d28,d33,d39,d42,d81]

def f1234 : List (ZP×ℕ) := [(fL,6),(d39,1),(d42,1),(d9,5),(fg,36)]
def e1234 := gate 735172768117305968021538905517981696 f1234

def f1235 : List (ZP×ℕ) := [(fL,6),(d39,1),(d42,1),(d9,5),(fg,36)]
def e1235 := gate 19123530827417601769396327776518144 f1235

def f1236 : List (ZP×ℕ) := [(fL,6),(d39,1),(d42,1),(d9,5),(fg,36)]
def e1236 := gate 37350646147300003455852202688512 f1236

def f1245 : List (ZP×ℕ) := [(fL,6),(d81,1),(d9,5),(fg,36)]
def e1245 := gate 19123530827417601769396327776518144 f1245

def f1246 : List (ZP×ℕ) := [(fL,6),(d81,1),(d9,5),(fg,36)]
def e1246 := gate 37350646147300003455852202688512 f1246

def f1256 : List (ZP×ℕ) := [(fL,6),(d24,2),(d33,1),(d9,5),(fg,36)]
def e1256 := gate 37350646147300003455852202688512 f1256

def f1345 : List (ZP×ℕ) := [(fL,6),(d17,2),(d28,1),(d5,1),(d7,2),(d9,5),(fg,36)]
def e1345 := gate 19123530827417601769396327776518144 f1345

def f1346 : List (ZP×ℕ) := [(fL,6),(d17,2),(d28,1),(d5,1),(d7,2),(d9,5),(fg,36)]
def e1346 := gate 37350646147300003455852202688512 f1346

def f1356 : List (ZP×ℕ) := [(fL,6),(d81,1),(d9,5),(fg,36)]
def e1356 := gate 37350646147300003455852202688512 f1356

def f1456 : List (ZP×ℕ) := [(fL,6),(d39,1),(d42,1),(d9,5),(fg,36)]
def e1456 := gate 37350646147300003455852202688512 f1456

def f2345 : List (ZP×ℕ) := [(fL,6),(d17,2),(d28,1),(d5,1),(d7,2),(d9,5),(fg,36)]
def e2345 := gate 9791247783637812105930919821577289728 f2345

def f2346 : List (ZP×ℕ) := [(fL,6),(d17,2),(d28,1),(d5,1),(d7,2),(d9,5),(fg,36)]
def e2346 := gate 19123530827417601769396327776518144 f2346

def f2356 : List (ZP×ℕ) := [(fL,6),(d81,1),(d9,5),(fg,36)]
def e2356 := gate 19123530827417601769396327776518144 f2356

def f2456 : List (ZP×ℕ) := [(fL,6),(d39,1),(d42,1),(d9,5),(fg,36)]
def e2456 := gate 19123530827417601769396327776518144 f2456

def f3456 : List (ZP×ℕ) := [(fL,6),(d39,1),(d42,1),(d9,5),(fg,36)]
def e3456 := gate 735172768117305968021538905517981696 f3456

end RKResearch.Certified.Graded.IntegralWord.PackedCuts
