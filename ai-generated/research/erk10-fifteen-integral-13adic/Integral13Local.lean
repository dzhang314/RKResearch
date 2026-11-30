module

public import Init

/-! Finite cancellation and Hensel-seed arithmetic for the rational tower. -/

@[expose] public section

namespace ERK10ThirteenAdicLocal

set_option maxRecDepth 4000

set_option maxHeartbeats 0

def evalP (c : List Nat) (v m : Nat) : Nat := c.foldr (fun x s => (x+v*s)%m) 0

def eval3 (c : List (List (List Nat))) (t d a m : Nat) : Nat := evalP (c.map (fun row => evalP (row.map (fun r => evalP r t m)) d m)) a m

def m : Nat := 28561

def t : Nat := 5709

def d : Nat := 367

def a : Nat := 26501

example : evalP [14966, 27836, 25845, 9399] t m = 0 ∧ evalP [27836, 23129, 28197] t 13 = 7 := by decide +kernel

example : evalP (([[0, 1, 0], [28557, 8708, 0], [1, 0, 0]] : List (List Nat)).map (fun s => evalP s t m)) d m = 0 ∧ evalP (([[28557, 8708, 0], [2, 0, 0]] : List (List Nat)).map (fun s => evalP s t 13)) d 13 = 11 := by decide +kernel

example : evalP (([[11748, 12254, 2522], [26846, 7693, 1040], [1, 0, 0]] : List (List Nat)).map (fun s => evalP s t m)) a m = 0 ∧ evalP (([[26846, 7693, 1040], [2, 0, 0]] : List (List Nat)).map (fun s => evalP s t 13)) a 13 = 9 := by decide +kernel

theorem entry000 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry001 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry002 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry003 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry004 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry005 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry006 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry007 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry008 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry009 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry010 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry011 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry012 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry013 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry014 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry015 : eval3 [[[10985, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 5 := by decide +kernel

theorem entry016 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry017 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry018 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry019 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry020 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry021 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry022 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry023 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry024 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry025 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry026 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry027 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry028 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry029 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry030 : eval3 [[[17576, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 8 := by decide +kernel

theorem entry031 : eval3 [[[6591, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 3 := by decide +kernel

theorem entry032 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry033 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry034 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry035 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry036 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry037 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry038 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry039 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry040 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry041 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry042 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry043 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry044 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry045 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry046 : eval3 [[[13182, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 6 := by decide +kernel

theorem entry047 : eval3 [[[24167, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 11 := by decide +kernel

theorem entry048 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry049 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry050 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry051 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry052 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry053 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry054 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry055 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry056 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry057 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry058 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry059 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry060 : eval3 [[[26364, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 12 := by decide +kernel

theorem entry061 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry062 : eval3 [[[10985, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 5 := by decide +kernel

theorem entry063 : eval3 [[[8788, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 4 := by decide +kernel

theorem entry064 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry065 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry066 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry067 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry068 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry069 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry070 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry071 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry072 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry073 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry074 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry075 : eval3 [[[15379, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 7 := by decide +kernel

theorem entry076 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry077 : eval3 [[[19773, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 9 := by decide +kernel

theorem entry078 : eval3 [[[4394, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 2 := by decide +kernel

theorem entry079 : eval3 [[[26364, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 12 := by decide +kernel

theorem entry080 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry081 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry082 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry083 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry084 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry085 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry086 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry087 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry088 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry089 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry090 : eval3 [[[8788, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 4 := by decide +kernel

theorem entry091 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry092 : eval3 [[[19773, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 9 := by decide +kernel

theorem entry093 : eval3 [[[4394, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 2 := by decide +kernel

theorem entry094 : eval3 [[[8788, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 4 := by decide +kernel

theorem entry095 : eval3 [[[13182, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 6 := by decide +kernel

theorem entry096 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry097 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry098 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry099 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry100 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry101 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry102 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry103 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry104 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry105 : eval3 [[[19773, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 9 := by decide +kernel

theorem entry106 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry107 : eval3 [[[21970, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 10 := by decide +kernel

theorem entry108 : eval3 [[[17576, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 8 := by decide +kernel

theorem entry109 : eval3 [[[2197, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 1 := by decide +kernel

theorem entry110 : eval3 [[[6591, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 3 := by decide +kernel

theorem entry111 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry112 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry113 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry114 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry115 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry116 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry117 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry118 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry119 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry120 : eval3 [[[5624, 18325, 18428], [27794, 20358, 21996]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 11 := by decide +kernel

theorem entry121 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry122 : eval3 [[[17055, 4250, 17333], [2145, 17355, 11024]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 5 := by decide +kernel

theorem entry123 : eval3 [[[27151, 2035, 12634], [27404, 8814, 12402]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 4 := by decide +kernel

theorem entry124 : eval3 [[[11149, 21484, 22523], [5317, 22048, 8645]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 5 := by decide +kernel

theorem entry125 : eval3 [[[1397, 2853, 1107], [20254, 1495, 10075]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 4 := by decide +kernel

theorem entry126 : eval3 [[[25407, 2059, 11576], [8372, 13611, 20085]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 1 := by decide +kernel

theorem entry127 : eval3 [[[19870, 1722, 2082], [25155, 2002, 1456]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 5 := by decide +kernel

theorem entry128 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry129 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry130 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry131 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry132 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry133 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry134 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry135 : eval3 [[[6292, 6968, 4069], [767, 8203, 6565]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 12 := by decide +kernel

theorem entry136 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry137 : eval3 [[[27014, 19240, 9399], [26416, 11206, 17537]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 3 := by decide +kernel

theorem entry138 : eval3 [[[8970, 21645, 14144], [1157, 19747, 16159]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 5 := by decide +kernel

theorem entry139 : eval3 [[[7137, 10010, 13871], [23244, 6513, 19916]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 8 := by decide +kernel

theorem entry140 : eval3 [[[12662, 15366, 4784], [8307, 27066, 18486]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 8 := by decide +kernel

theorem entry141 : eval3 [[[3003, 13312, 26858], [20189, 14950, 8476]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 8 := by decide +kernel

theorem entry142 : eval3 [[[22802, 27703, 12558], [3406, 26559, 27105]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 6 := by decide +kernel

theorem entry143 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry144 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry145 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry146 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry147 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry148 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry149 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry150 : eval3 [[[13182, 19773, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 11 := by decide +kernel

theorem entry151 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry152 : eval3 [[[26364, 10985, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 9 := by decide +kernel

theorem entry153 : eval3 [[[15379, 8788, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 2 := by decide +kernel

theorem entry154 : eval3 [[[19773, 10985, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 6 := by decide +kernel

theorem entry155 : eval3 [[[24167, 15379, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 12 := by decide +kernel

theorem entry156 : eval3 [[[6591, 6591, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 9 := by decide +kernel

theorem entry157 : eval3 [[[7098, 18421, 2197], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 9 := by decide +kernel

theorem entry158 : eval3 [[[18759, 507, 24167], [9633, 20449, 13182]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 6 := by decide +kernel

theorem entry159 : eval3 [[[4901, 22815, 2197], [18928, 8112, 15379]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 11 := by decide +kernel

theorem entry160 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry161 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry162 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry163 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry164 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry165 : eval3 [[[6591, 19773, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 8 := by decide +kernel

theorem entry166 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry167 : eval3 [[[6591, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 3 := by decide +kernel

theorem entry168 : eval3 [[[10985, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 5 := by decide +kernel

theorem entry169 : eval3 [[[26364, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 12 := by decide +kernel

theorem entry170 : eval3 [[[17576, 19773, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry171 : eval3 [[[17576, 13182, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 7 := by decide +kernel

theorem entry172 : eval3 [[[26871, 18421, 2197], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 5 := by decide +kernel

theorem entry173 : eval3 [[[3380, 9295, 24167], [5239, 20449, 13182]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 1 := by decide +kernel

theorem entry174 : eval3 [[[507, 22815, 2197], [23322, 8112, 15379]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 2 := by decide +kernel

theorem entry175 : eval3 [[[19773, 10985, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 6 := by decide +kernel

theorem entry176 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry177 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry178 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry179 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry180 : eval3 [[[19773, 13182, 0], [0, 0, 0]], [[15379, 13182, 0], [0, 0, 0]]] t d a m = 2197 * 11 := by decide +kernel

theorem entry181 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry182 : eval3 [[[13182, 8788, 0], [0, 0, 0]], [[0, 2197, 0], [0, 0, 0]]] t d a m = 2197 * 2 := by decide +kernel

theorem entry183 : eval3 [[[21970, 24167, 0], [0, 0, 0]], [[0, 13182, 0], [0, 0, 0]]] t d a m = 2197 * 12 := by decide +kernel

theorem entry184 : eval3 [[[0, 24167, 0], [0, 0, 0]], [[17576, 19773, 0], [0, 0, 0]]] t d a m = 2197 * 9 := by decide +kernel

theorem entry185 : eval3 [[[8788, 6591, 0], [0, 0, 0]], [[2197, 13182, 0], [0, 0, 0]]] t d a m = 2197 * 10 := by decide +kernel

theorem entry186 : eval3 [[[17576, 26364, 0], [0, 0, 0]], [[21970, 6591, 0], [0, 0, 0]]] t d a m = 2197 * 1 := by decide +kernel

theorem entry187 : eval3 [[[23153, 9295, 24167], [0, 0, 0]], [[1183, 24674, 24167], [0, 0, 0]]] t d a m = 2197 * 5 := by decide +kernel

theorem entry188 : eval3 [[[23998, 14365, 8788], [26871, 5239, 2197]], [[8619, 14365, 8788], [7098, 11830, 2197]]] t d a m = 2197 * 2 := by decide +kernel

theorem entry189 : eval3 [[[16562, 26871, 24167], [1690, 23322, 26364]], [[25350, 2704, 24167], [21463, 16731, 26364]]] t d a m = 2197 * 4 := by decide +kernel

theorem entry190 : eval3 [[[24167, 8788, 0], [0, 0, 0]], [[19773, 19773, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry191 : eval3 [[[6591, 2197, 0], [0, 0, 0]], [[4394, 13182, 0], [0, 0, 0]]] t d a m = 2197 * 12 := by decide +kernel

theorem entry192 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry193 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry194 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry195 : eval3 [[[13182, 8788, 0], [0, 0, 0]], [[2197, 6591, 0], [0, 0, 0]]] t d a m = 2197 * 11 := by decide +kernel

theorem entry196 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry197 : eval3 [[[21970, 15379, 0], [0, 0, 0]], [[0, 26364, 0], [0, 0, 0]]] t d a m = 2197 * 10 := by decide +kernel

theorem entry198 : eval3 [[[17576, 6591, 0], [0, 0, 0]], [[0, 15379, 0], [0, 0, 0]]] t d a m = 2197 * 8 := by decide +kernel

theorem entry199 : eval3 [[[26364, 24167, 0], [0, 0, 0]], [[0, 8788, 0], [0, 0, 0]]] t d a m = 2197 * 12 := by decide +kernel

theorem entry200 : eval3 [[[24167, 0, 0], [0, 0, 0]], [[2197, 15379, 0], [0, 0, 0]]] t d a m = 2197 * 12 := by decide +kernel

theorem entry201 : eval3 [[[15379, 13182, 0], [0, 0, 0]], [[0, 17576, 0], [0, 0, 0]]] t d a m = 2197 * 1 := by decide +kernel

theorem entry202 : eval3 [[[507, 845, 2197], [0, 0, 0]], [[3042, 22646, 13182], [0, 0, 0]]] t d a m = 2197 * 7 := by decide +kernel

theorem entry203 : eval3 [[[5577, 24674, 24167], [5239, 2873, 13182]], [[507, 14027, 2197], [7267, 21632, 21970]]] t d a m = 2197 * 1 := by decide +kernel

theorem entry204 : eval3 [[[22477, 16224, 2197], [23322, 25688, 15379]], [[7436, 20449, 13182], [21294, 6929, 6591]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry205 : eval3 [[[4394, 17576, 0], [0, 0, 0]], [[21970, 0, 0], [0, 0, 0]]] t d a m = 2197 * 10 := by decide +kernel

theorem entry206 : eval3 [[[19773, 21970, 0], [0, 0, 0]], [[10985, 24167, 0], [0, 0, 0]]] t d a m = 2197 * 10 := by decide +kernel

theorem entry207 : eval3 [[[2197, 21970, 0], [0, 0, 0]], [[6591, 0, 0], [0, 0, 0]]] t d a m = 2197 * 3 := by decide +kernel

theorem entry208 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry209 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry210 : eval3 [[[8788, 21970, 0], [0, 0, 0]], [[4394, 4394, 0], [0, 0, 0]]] t d a m = 2197 * 1 := by decide +kernel

theorem entry211 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry212 : eval3 [[[17576, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 8 := by decide +kernel

theorem entry213 : eval3 [[[19773, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 9 := by decide +kernel

theorem entry214 : eval3 [[[17576, 19773, 0], [0, 0, 0]], [[24167, 15379, 0], [0, 0, 0]]] t d a m = 2197 * 6 := by decide +kernel

theorem entry215 : eval3 [[[21970, 10985, 0], [0, 0, 0]], [[0, 10985, 0], [0, 0, 0]]] t d a m = 2197 * 12 := by decide +kernel

theorem entry216 : eval3 [[[10985, 19773, 0], [0, 0, 0]], [[19773, 6591, 0], [0, 0, 0]]] t d a m = 2197 * 11 := by decide +kernel

theorem entry217 : eval3 [[[19773, 19773, 0], [0, 0, 0]], [[3380, 18083, 24167], [0, 0, 0]]] t d a m = 2197 * 8 := by decide +kernel

theorem entry218 : eval3 [[[15379, 2197, 0], [10985, 13182, 0]], [[26195, 12168, 8788], [20280, 22815, 2197]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry219 : eval3 [[[8788, 26364, 0], [17576, 15379, 0]], [[1183, 4901, 24167], [8281, 5746, 26364]]] t d a m = 2197 * 1 := by decide +kernel

theorem entry220 : eval3 [[[15379, 0, 0], [0, 0, 0]], [[6591, 26364, 0], [0, 0, 0]]] t d a m = 2197 * 1 := by decide +kernel

theorem entry221 : eval3 [[[15379, 4394, 0], [0, 0, 0]], [[21970, 2197, 0], [0, 0, 0]]] t d a m = 2197 * 4 := by decide +kernel

theorem entry222 : eval3 [[[21970, 10985, 0], [0, 0, 0]], [[2197, 26364, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry223 : eval3 [[[8788, 6591, 0], [0, 0, 0]], [[4394, 15379, 0], [0, 0, 0]]] t d a m = 2197 * 5 := by decide +kernel

theorem entry224 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry225 : eval3 [[[6591, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 3 := by decide +kernel

theorem entry226 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry227 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry228 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry229 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry230 : eval3 [[[17576, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 8 := by decide +kernel

theorem entry231 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry232 : eval3 [[[8788, 24167, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry233 : eval3 [[[4394, 21970, 0], [13182, 4394, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry234 : eval3 [[[2197, 10985, 0], [15379, 24167, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 7 := by decide +kernel

theorem entry235 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry236 : eval3 [[[17576, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 8 := by decide +kernel

theorem entry237 : eval3 [[[13182, 17576, 0], [0, 0, 0]], [[4394, 21970, 0], [0, 0, 0]]] t d a m = 2197 * 7 := by decide +kernel

theorem entry238 : eval3 [[[10985, 10985, 0], [0, 0, 0]], [[24167, 6591, 0], [0, 0, 0]]] t d a m = 2197 * 4 := by decide +kernel

theorem entry239 : eval3 [[[6591, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 3 := by decide +kernel

theorem entry240 : eval3 [[[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 0 := by decide +kernel

theorem entry241 : eval3 [[[10985, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 5 := by decide +kernel

theorem entry242 : eval3 [[[24167, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 11 := by decide +kernel

theorem entry243 : eval3 [[[8788, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 4 := by decide +kernel

theorem entry244 : eval3 [[[17576, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 8 := by decide +kernel

theorem entry245 : eval3 [[[8788, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 4 := by decide +kernel

theorem entry246 : eval3 [[[26364, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 12 := by decide +kernel

theorem entry247 : eval3 [[[10985, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 5 := by decide +kernel

theorem entry248 : eval3 [[[21970, 24167, 0], [2197, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 9 := by decide +kernel

theorem entry249 : eval3 [[[2197, 0, 0], [26364, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 11 := by decide +kernel

theorem entry250 : eval3 [[[21970, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 10 := by decide +kernel

theorem entry251 : eval3 [[[21970, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 10 := by decide +kernel

theorem entry252 : eval3 [[[4394, 21970, 0], [0, 0, 0]], [[2197, 0, 0], [0, 0, 0]]] t d a m = 2197 * 3 := by decide +kernel

theorem entry253 : eval3 [[[2197, 0, 0], [0, 0, 0]], [[26364, 0, 0], [0, 0, 0]]] t d a m = 2197 * 7 := by decide +kernel

theorem entry254 : eval3 [[[2197, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 1 := by decide +kernel

theorem entry255 : eval3 [[[6591, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]] t d a m = 2197 * 3 := by decide +kernel

example : (3*9)%13=1 := by decide +kernel

end ERK10ThirteenAdicLocal
