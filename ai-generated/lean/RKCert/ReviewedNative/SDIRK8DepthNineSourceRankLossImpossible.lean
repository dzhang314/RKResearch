module

public import Init

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

@[expose] public section
namespace RKCert.Portable.SDIRK8DepthNineSourceRankLossImpossible

def base : Nat := 1000000000
def zeros (p : Nat) : Nat → Nat → Bool
  | 0, n => n == 0
  | k+1, n => ((n % base) % p == 0) && zeros p k (n / base)

def q0f : Nat := 0x3b9acb1d
def q0b0 : Nat := 0x2df
def q0b1 : Nat := 0x24
def q0b2 : Nat := 0x29c
def q0b3 : Nat := 0xa8
def q0b4 : Nat := 0x2d0
def q0b5 : Nat := 0x152
def q0b6 : Nat := 0x11e
def q0b7 : Nat := 0x9d
def q0b8 : Nat := 0x3a1
def q0s0 : Nat := 0x1a2
def q0s1 : Nat := 0x3a8
def q0s2 : Nat := 0x256
def q0s3 : Nat := 0x350
def q0s4 : Nat := 0x1ec
def q0s5 : Nat := 0x2ba
def q0s6 : Nat := 0x3df
def q0s7 : Nat := 0x17c
def q0s8 : Nat := 0x326
def q0t0 : Nat := 0x1ee
def q0t1 : Nat := 0x18f
def q0t2 : Nat := 0x38d
def q0t3 : Nat := 0xc3
def q0t4 : Nat := 0x51
def q0t5 : Nat := 0x33b
def q0t6 : Nat := 0x38a
def q0t7 : Nat := 0x81
def q0t8 : Nat := 0x60
def q0m0 : Nat := 0x24e
def q0m1 : Nat := 0x4b
def q0m2 : Nat := 0xf8
def q0m3 : Nat := 0x1e2
def q0m4 : Nat := 0x231
def q0m5 : Nat := 0x372
def q0m6 : Nat := 0x93
def q0m7 : Nat := 0x75
def q0m8 : Nat := 0x3a6
def q0c0 : Nat := 0x88
def q0c1 : Nat := 0x22a
def q0c2 : Nat := 0x2d4
def q0c3 : Nat := 0x246
def q0c4 : Nat := 0x1a2
def q0c5 : Nat := 0xe4
def q0c6 : Nat := 0x3ab
def q0c7 : Nat := 0x263
def q0c8 : Nat := 0x11b
def site0 : Bool := zeros 1009 4 (q0b0 * q0s0 + q0f * 0x0 + 0x203) &&
  zeros 1009 4 (q0c0 * q0t0 + q0f * 0x0 + 0x1a3) &&
  zeros 1009 4 (q0b1 * q0s1 + q0f * 0x0 + 0x262) &&
  zeros 1009 4 (q0c1 * q0t1 + q0f * 0x0 + 0x3a6) &&
  zeros 1009 4 (q0b2 * q0s2 + q0f * 0x0 + 0x64) &&
  zeros 1009 4 (q0c2 * q0t2 + q0f * 0x0 + 0x2f9) &&
  zeros 1009 4 (q0b3 * q0s3 + q0f * 0x0 + 0x32e) &&
  zeros 1009 4 (q0c3 * q0t3 + q0f * 0x0 + 0x20f) &&
  zeros 1009 4 (q0b4 * q0s4 + q0f * 0x0 + 0x3a0) &&
  zeros 1009 4 (q0c4 * q0t4 + q0f * 0x0 + 0x1c0) &&
  zeros 1009 4 (q0b5 * q0s5 + q0f * 0x0 + 0xb6) &&
  zeros 1009 4 (q0c5 * q0t5 + q0f * 0x0 + 0x7f) &&
  zeros 1009 4 (q0b6 * q0s6 + q0f * 0x0 + 0x67) &&
  zeros 1009 4 (q0c6 * q0t6 + q0f * 0x0 + 0x35e) &&
  zeros 1009 4 (q0b7 * q0s7 + q0f * 0x0 + 0x370) &&
  zeros 1009 4 (q0c7 * q0t7 + q0f * 0x0 + 0x37c) &&
  zeros 1009 4 (q0b8 * q0s8 + q0f * 0x0 + 0x391) &&
  zeros 1009 4 (q0c8 * q0t8 + q0f * 0x0 + 0x4b) &&
  zeros 1009 4 (q0t0 * q0s0 + q0t1 * q0s1 + q0t2 * q0s2 + q0t3 * q0s3 + q0t4 * q0s4 + q0t5 * q0s5 + q0t6 * q0s6 + q0t7 * q0s7 + q0t8 * q0s8 + q0f * 0x0 + 0x38b) &&
  (0x66 != 0) &&
  zeros 1009 4 (q0m0 * q0s0 + q0m1 * q0s1 + q0m2 * q0s2 + q0m3 * q0s3 + q0m4 * q0s4 + q0m5 * q0s5 + q0m6 * q0s6 + q0m7 * q0s7 + q0m8 * q0s8 + q0f * 0x0 + 0x2cc) &&
  (0x125 != 0)

def q1f : Nat := 0x3b9acddc
def q1b0 : Nat := 0x105
def q1b1 : Nat := 0x12f
def q1b2 : Nat := 0xb2
def q1b3 : Nat := 0x1d0
def q1b4 : Nat := 0xee
def q1b5 : Nat := 0x2ee
def q1b6 : Nat := 0x273
def q1b7 : Nat := 0x1af
def q1b8 : Nat := 0x311
def q1s0 : Nat := 0x1a2
def q1s1 : Nat := 0x3a8
def q1s2 : Nat := 0x31d
def q1s3 : Nat := 0x2af
def q1s4 : Nat := 0x2b9
def q1s5 : Nat := 0x18f
def q1s6 : Nat := 0x76
def q1s7 : Nat := 0x3e4
def q1s8 : Nat := 0x130
def q1t0 : Nat := 0x7e
def q1t1 : Nat := 0x4f
def q1t2 : Nat := 0x25e
def q1t3 : Nat := 0x3a5
def q1t4 : Nat := 0x19a
def q1t5 : Nat := 0x24a
def q1t6 : Nat := 0x149
def q1t7 : Nat := 0x1c3
def q1t8 : Nat := 0x204
def q1m0 : Nat := 0x3e0
def q1m1 : Nat := 0x17b
def q1m2 : Nat := 0x26a
def q1m3 : Nat := 0x2e0
def q1m4 : Nat := 0x14e
def q1m5 : Nat := 0x3cd
def q1m6 : Nat := 0xb1
def q1m7 : Nat := 0x68
def q1m8 : Nat := 0x2dc
def q1c0 : Nat := 0x88
def q1c1 : Nat := 0x22a
def q1c2 : Nat := 0x15
def q1c3 : Nat := 0x348
def q1c4 : Nat := 0x368
def q1c5 : Nat := 0x2da
def q1c6 : Nat := 0x3ab
def q1c7 : Nat := 0x263
def q1c8 : Nat := 0x11b
def site1 : Bool := zeros 1009 4 (q1b0 * q1s0 + q1f * 0x0 + 0x373) &&
  zeros 1009 4 (q1c0 * q1t0 + q1f * 0x0 + 0x11) &&
  zeros 1009 4 (q1b1 * q1s1 + q1f * 0x0 + 0x3a2) &&
  zeros 1009 4 (q1c1 * q1t1 + q1f * 0x0 + 0x276) &&
  zeros 1009 4 (q1b2 * q1s2 + q1f * 0x0 + 0x193) &&
  zeros 1009 4 (q1c2 * q1t2 + q1f * 0x0 + 0x187) &&
  zeros 1009 4 (q1b3 * q1s3 + q1f * 0x0 + 0x4c) &&
  zeros 1009 4 (q1c3 * q1t3 + q1f * 0x0 + 0x111) &&
  zeros 1009 4 (q1b4 * q1s4 + q1f * 0x0 + 0x257) &&
  zeros 1009 4 (q1c4 * q1t4 + q1f * 0x0 + 0x2a3) &&
  zeros 1009 4 (q1b5 * q1s5 + q1f * 0x0 + 0x1a7) &&
  zeros 1009 4 (q1c5 * q1t5 + q1f * 0x0 + 0x24) &&
  zeros 1009 4 (q1b6 * q1s6 + q1f * 0x0 + 0x2a8) &&
  zeros 1009 4 (q1c6 * q1t6 + q1f * 0x0 + 0x340) &&
  zeros 1009 4 (q1b7 * q1s7 + q1f * 0x0 + 0x22e) &&
  zeros 1009 4 (q1c7 * q1t7 + q1f * 0x0 + 0x389) &&
  zeros 1009 4 (q1b8 * q1s8 + q1f * 0x0 + 0x1ed) &&
  zeros 1009 4 (q1c8 * q1t8 + q1f * 0x0 + 0x115) &&
  zeros 1009 4 (q1t0 * q1s0 + q1t1 * q1s1 + q1t2 * q1s2 + q1t3 * q1s3 + q1t4 * q1s4 + q1t5 * q1s5 + q1t6 * q1s6 + q1t7 * q1s7 + q1t8 * q1s8 + q1f * 0x0 + 0x203) &&
  (0x1ee != 0) &&
  zeros 1009 4 (q1m0 * q1s0 + q1m1 * q1s1 + q1m2 * q1s2 + q1m3 * q1s3 + q1m4 * q1s4 + q1m5 * q1s5 + q1m6 * q1s6 + q1m7 * q1s7 + q1m8 * q1s8 + q1f * 0x0 + 0x327) &&
  (0xca != 0)

def q2f : Nat := 0xde0b757ccaa4da9
def q2b0 : Nat := 0xa7def2edbe
def q2b1 : Nat := 0x1ac688c0f4
def q2b2 : Nat := 0x3769e7ce7c
def q2b3 : Nat := 0x5fb182503b
def q2b4 : Nat := 0xd722b11bc0
def q2b5 : Nat := 0x6c088e238
def q2b6 : Nat := 0xbd862e4c65
def q2b7 : Nat := 0x728d7c39aa
def q2b8 : Nat := 0x5a569a2abe
def q2s0 : Nat := 0x136
def q2s1 : Nat := 0x5c
def q2s2 : Nat := 0x55ae826a2
def q2s3 : Nat := 0x2e555309d9
def q2s4 : Nat := 0x4a817c8ab
def q2s5 : Nat := 0xbfda3a31ba
def q2s6 : Nat := 0x19254d3a3b
def q2s7 : Nat := 0xab5d04c359
def q2s8 : Nat := 0xe072e0a813
def q2t0 : Nat := 0x58f0f96dfd
def q2t1 : Nat := 0x3a35294555
def q2t2 : Nat := 0x901f466fd8
def q2t3 : Nat := 0xa6021c9b8a
def q2t4 : Nat := 0x531edbb34c
def q2t5 : Nat := 0x8b3b93decc
def q2t6 : Nat := 0x737be7631e
def q2t7 : Nat := 0x21fe47369d
def q2t8 : Nat := 0x84f24091a6
def q2m0 : Nat := 0x51b93af8da
def q2m1 : Nat := 0xc0c8a55b82
def q2m2 : Nat := 0xb2d0601f
def q2m3 : Nat := 0xcdd2818b34
def q2m4 : Nat := 0xd27a995092
def q2m5 : Nat := 0x996f75ffa9
def q2m6 : Nat := 0x7251e16e88
def q2m7 : Nat := 0x98bca5a23c
def q2m8 : Nat := 0x5a9234f57f
def q2c0 : Nat := 0xf7
def q2c1 : Nat := 0x22d
def q2c2 : Nat := 0x3b9aca00
def q2c3 : Nat := 0x131794b6a8
def q2c4 : Nat := 0x257c590ca2
def q2c5 : Nat := 0x12a05f201f
def q2c6 : Nat := 0xe4
def q2c7 : Nat := 0x92
def q2c8 : Nat := 0x40
def site2 : Bool := zeros 1033 6 (q2b0 * q2s0 + q2f * 0x0 + 0x97929fb00c) &&
  zeros 1033 6 (q2c0 * q2t0 + q2f * 0x0 + 0x9eca5e252f) &&
  zeros 1033 6 (q2b1 * q2s1 + q2f * 0x0 + 0xb64e6fd8b4) &&
  zeros 1033 6 (q2c1 * q2t1 + q2f * 0x0 + 0x2fbaf3c287) &&
  zeros 1033 6 (q2b2 * q2s2 + q2f * 0x2d4 + 0x606452ae31) &&
  zeros 1033 6 (q2c2 * q2t2 + q2f * 0x19e + 0xefd0c8bdea) &&
  zeros 1033 6 (q2b3 * q2s3 + q2f * 0x353 + 0x4a817c827f) &&
  zeros 1033 6 (q2c3 * q2t3 + q2f * 0x19f + 0x22b11792d5) &&
  zeros 1033 6 (q2b4 * q2s4 + q2f * 0x72 + 0x9d64bd6abd) &&
  zeros 1033 6 (q2c4 * q2t4 + q2f * 0x173 + 0x1e08ffcd77) &&
  zeros 1033 6 (q2b5 * q2s5 + q2f * 0x380 + 0x6548053f3d) &&
  zeros 1033 6 (q2c5 * q2t5 + q2f * 0x2c7 + 0x5714231e60) &&
  zeros 1033 6 (q2b6 * q2s6 + q2f * 0x39e + 0x7d07b1baeb) &&
  zeros 1033 6 (q2c6 * q2t6 + q2f * 0x0 + 0x7e31b7af81) &&
  zeros 1033 6 (q2b7 * q2s7 + q2f * 0x1d7 + 0xce8551e76c) &&
  zeros 1033 6 (q2c7 * q2t7 + q2f * 0x0 + 0x57c6f37bcd) &&
  zeros 1033 6 (q2b8 * q2s8 + q2f * 0x3b3 + 0x6b91588c63) &&
  zeros 1033 6 (q2c8 * q2t8 + q2f * 0x0 + 0x95f164288a) &&
  zeros 1033 6 (q2t0 * q2s0 + q2t1 * q2s1 + q2t2 * q2s2 + q2t3 * q2s3 + q2t4 * q2s4 + q2t5 * q2s5 + q2t6 * q2s6 + q2t7 * q2s7 + q2t8 * q2s8 + q2f * 0xd0 + 0xb70140378c) &&
  (0x398258e67d != 0) &&
  zeros 1033 6 (q2m0 * q2s0 + q2m1 * q2s1 + q2m2 * q2s2 + q2m3 * q2s3 + q2m4 * q2s4 + q2m5 * q2s5 + q2m6 * q2s6 + q2m7 * q2s7 + q2m8 * q2s8 + q2f * 0x2eb + 0x67d7abec7e) &&
  (0x88abed318b != 0)

theorem allSourceColumnNorms : site0 = true ∧
    site1 = true ∧
    site2 = true := by decide

end RKCert.Portable.SDIRK8DepthNineSourceRankLossImpossible

#print axioms RKCert.Portable.SDIRK8DepthNineSourceRankLossImpossible.allSourceColumnNorms
