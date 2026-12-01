module

public import Init

@[expose] public section
namespace RKCert.Portable.SDIRK8DepthEightCleanLong

def residue0 : Bool :=
  ((0x373751cf5640ddf7d91136d9066cde3247bb * 0xb04513759b6a451099926c6f02c032b7716df44beec90fce5f82fba8c5ac1657b19d52f1c7bd9a5af35e454567ae953400748f87fcfff7cc02a1916cc800000 + 0x7c4124b3f4b4c71e300e23ae9a78d818654ed73dc5f2f7b9dc0fec77617c0fcbfb3ce5252adb1b8de3a63852fd9b2c599a0fc1e26e2afac09ef8d14 * 0x446c3b43c720c67b674c5c67745644f98ac8331b12 + 0x3f0 : Nat) == 1009 * 0x9add4ea734079240875fe0dde2890287e507a96d4686fe266a30d3a2f40f6a68ce5ba8b5081fae3966bdd3c58cbaaa851c595a46cf780f872d6cd8355d17a367bd956f6fe571eb99dc5fd24288a538d8)

def residue1 : Bool :=
  ((0x3bf4322f0aa * 0x4f8d708b9be9cc83c4a0e8f95ffec29ef800 + 0x5f73c1627f8c1b805ec2aeac923 * 0x27a421e0b7d321f093f + 0x3f0 : Nat) == 1009 * 0x4f61908cb74033e42d1898a75334e952645ea886005d)

def residue2 : Bool :=
  ((0x61ef3426518 * 0x111ab769da5a76e27f37585e42dd40a0fc00 + 0x1e06a92116c66e08709b8623d123 * 0x27a421e0b7d321f093f + 0x3f0 : Nat) == 1009 * 0x2d6fdf3ce0a03121124fe7768439b730f90c7c50685d)

def residue3 : Bool :=
  ((0x1b8cf752ab96d022de642ff323208fd1dcd1 * 0x133a1d0c534dabcf6272ec55a13865383fc3f9c91b365d96b0b2a5a2f729a1da3d15f41f09388f57b3f403c40c3e2e8f3d3d48642897aa590ccb5ffd88700000 + 0x4f6193421bbb82dc806af6a7c7141a05dc402e93bbc3cfaaf9717a1b3c92822c40b3752ff9d096c0660d38c18425a24e4c0b9093b0f2367132a4ed2 * 0x446c3b8485992f2919ca3ae35e743ae0c2ec963d5b + 0x406 : Nat) == 1031 * 0x83dbf7d6fc5bdb1a90229099eb06a8a367d771264760a1d9ad72d7acc3ff8a109d0ec6d5815d882c24979a530e66f95e00b98f7928b13c2e2594ef6450b4cac92da7cadc71eb24e5f7ee2cf4f1ace4f4)

def residue4 : Bool :=
  ((0x7708dfe8a53 * 0x5f9fab7bbea2c782b4efc4dac1a3e30d8400 + 0x14f441106050a1f42e7bcaa8665c * 0x71809e44493fea199d2 + 0x406 : Nat) == 1031 * 0xd58dcc6a263bd6f645fb70acdb55f6dc53cb4324ed12)

def residue5 : Bool :=
  ((0x6ee2b64a8f4 * 0x44a5a3fae6c843be0b3a95f6c0796a301000 + 0x32af2f25bc9d1f44dbc72874465c * 0x71809e44493fea199d2 + 0x406 : Nat) == 1031 * 0xcf68131b5b4d911b846c65a8bc30ad8be74c85e31912)

theorem allSixPhysicalProjectionGcdUnits : (residue0 &&
    residue1 &&
    residue2 &&
    residue3 &&
    residue4 &&
    residue5) = true := by decide

end RKCert.Portable.SDIRK8DepthEightCleanLong

#print axioms RKCert.Portable.SDIRK8DepthEightCleanLong.allSixPhysicalProjectionGcdUnits
