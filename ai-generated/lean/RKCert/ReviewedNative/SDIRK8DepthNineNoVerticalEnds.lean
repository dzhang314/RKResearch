module

public import Init

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

@[expose] public section
namespace RKCert.Portable.SDIRK8DepthNineNoVerticalEnds

def base : Nat := 1000000000
def zeros : Nat → Nat → Bool
  | 0, n => n == 0
  | k+1, n => ((n % base) % 1013 == 0) && zeros k (n / base)
def unit (k n : Nat) : Bool := ((n % base) % 1013 == 1) && zeros k (n / base)

def dot (p : Nat) (a b : List Nat) : Nat := (List.zipWith (· * ·) a b).sum % p
def lin (p r : Nat) (s : List Nat) : List Nat :=
  List.zipWith (fun a b => (a + p - (r*b)%p)%p) (0::s) (s++[0])
def scaledIntegral (p : Nat) (roots : List Nat) : Nat :=
  let coeffs := roots.foldl (fun s r => lin p r s) [1]
  (List.zipWith (fun a j => a*(40320/(j+1))) coeffs (List.range coeffs.length)).sum % p
def separate (p integral : Nat) (w : List Nat) (col : List (List Nat)) (square roots : List Nat) : Bool :=
  col.all (fun a => dot p w a == 0) && dot p w square != 0 &&
    scaledIntegral p roots == integral && integral != 0
def a0 : Nat := 0x745873af2b804d4130f1d94eb85c6602ac3dc825e9cd0286e9b3f92b435f01613f73927f5e603
def b0 : Nat := 0x3dabfee331ebb66ce07a162d9bca9a52f744b4570262f88707f4d9e385248b76847ff2
def s0 : Nat := 0x197816ce12e144d0354601361aca5bb2f5ba982bf91fd85c18d83a9f2a7ad8
def t0 : Nat := 0x5bfb0da7ad4d166fb54a7b56f4794f1c7a3f1416fc817800643811843e84fdfbd58386
def a1 : Nat := 0xdb471895ca136f826126565526b333f7d711a2407e959ef86392020d3fcf41e063c01
def b1 : Nat := 0x75b94cd108a59970a9c24c92cdcb7bf45e90ca0745a83621514b325aedb3e8
def s1 : Nat := 0x4b5b58ee55862de374171e72bcca896860630e2cb6953918d23a06a
def t1 : Nat := 0x1b0f9830fd04c9ca71f680030d2c2b4fd42f6d090158248a0d6ee12bccb5856
def a2 : Nat := 0xdb471895ca136f826126565526b333f7d711a2407e959ef86392020d3fcf41e063c01
def b2 : Nat := 0x75b94cd108a59970a9c24c92cdcb7bf45e90ca0745a83621514b325aedb3e8
def s2 : Nat := 0x4b5b58ee55862de374171e72bcca896860630e2cb6953918d23a06a
def t2 : Nat := 0x1b0f9830fd04c9ca71f680030d2c2b4fd42f6d090158248a0d6ee12bccb5856
def a3 : Nat := 0x1ccb52a13d715958d3732441fd9055c88784f8b0f2c937601a5afc7f47c8a0d
def b3 : Nat := 0x7b36e8a12c354d9a66dc546eca2e33f3efa95ffbec104c5fa7dffe8
def s3 : Nat := 0x10eccd5adc9d4f6ec219e0f95395c8edf62a30a8a2afd228
def t3 : Nat := 0x5368b8a03d759d2fa63e28ea4b35694f99ca1dc3129c97c2a5139cf
def a4 : Nat := 0x11184839169c6a4f36c5af191a72eb40166201c3c6aef990c251b32b7c397353f8f2166f94b13b9393b1765c897c44e5d5402ec8ecf493a671e00077be4b82abcb4809d106417e19472292423555fe4c58528b58bf590463deb0c60f60b86e432562560ceb4f7a3be2765f9013a44857ead727fd264f2244e6f5ed565655ad7e2b93d05c9347cae7d581c534e565b7d7965372759613f883b5119a828cd541ccd4525e180374089686c51be999b31514b7c5eb536c7696ffefb741fd392e36d71d292fd4aa4ef876b894c51
def b4 : Nat := 0x1c8816427ce141f58737b5085090630793850d6e6b417dcd5dae61e7358e91125c755c1ef78927b3d3c609f67f7c29ec54580d96cad43aaf1ffe882f3932116085b68d7a8b275d4b31d81146c74018d3e0d9c191115c8a984671281a66295cf407a7ef7be21b520e8097d68d68cd0034a6f66dff2ac4224632668877001b82003ab3fdc5c1551149abd0d5bfa0381daef9cd49898c4dcad5acb63e538c4ac1720bae5d8b82f92663ec50ca2ec7c74f6b6be4275ca9
def s4 : Nat := 0x375776f3465d792f3b1dbfcccfc07a2bf8ffc48316649339623c1207cbd327580301884d971b4469b09f2025bfb06f67fe57f4fbbd36e260df582e6cbb75fa09e1e8d9faa4ac832811bb3e48c24d60b5a0562d9389703b52c81d08b5775d248593349010a9398c0e62380298d84e3c0876797401d9c300c3d1d00177f33f530e4d4e3dc9bf03e241209127b6f4a91131b60587f3ad83883d6b7b97b6b4e2e7b854a12eaa4ce8b4722775c44c25dfcfedbf
def t4 : Nat := 0x2a199fe38a40bce2518445f7e694bd43db4306f2acb8bf4fd77b36cac7ca6b8091c7f3a0bbed7db58a35f007178d9492aacc947167f1abe4ec3630023996095b98d42401ba52717cda2706a5a5c87bb6968d448a852a6bc2d5bf70a59b98280390ec6af5d609a53f5d784c57b1422c6b02406f11199fbf0367d54bcb7a3b611c4e62be1f42617cb3b600e5bbecd76a9835de37cccdfde0633bda43d5faa1b7a7a7370718634cd2c262e83f925f4c559afb5cad9d462691a9c25dac2473123ee500c3cba81407f9d
def a5 : Nat := 0x1dae9b491c9855729bb42590dc409fa128ada04428cc8e9f5fb08cbd9c175410032b40010ae94d82cfbae250818b585b2b19c4abbe1120778b44fc27a083e7ea4625160d98733be5914bf02c090ab82afaa2bd90974ff7c059decf6961948291c01e63e86d13cdedc35c333e1c0ca3b4d8c28fe79ecf996a08db705d36d88974dbc691e2cd506ab36c7393481ec85b444703b293e56d25a550d6abecbac78480ed01d5bc201471841be6b495bf8f5c566c3e707ca9
def b5 : Nat := 0x2539eef5e5113994e13baf947bb0a11a280280c2c12274da994de20ef67426882f27204d4215711e99375eb63f1465f3d37d03c37f91e44a91f187a09082047f4480ef50f82020cf8fdcac266c3df3f14d1034bb846f4f027d306ae4ca81e8799f283b24ebd4f3fe8ce23966d6b34d962a845c1a08faafce4d126ba488413a9fce15d0cc340ecd6671380e3aee997c8426520031794f70dd50726ad8d4b6d
def s5 : Nat := 0x784afdb468b60a14bebe6c215619422badb8b5bcdc0d1a03f958074a7e32a599479047c9f192a9381f824d10c4c7e0cb67b103d72a3e422086f96a4a105c0ead1c260d48e60af804d62a758ff5b14e5efa494bddde0d8c1deecc59eb3fea8a1dfa5a9d83a77d24162d0791c2eaf7ec91ab6a88753bd5c15b8a715cd426c243e16405f5cf177ef2847caaabc0b4fc41d22cf796c71c699421f292b
def t5 : Nat := 0x6d69a7e746b3cfe1e4c32affc77b8f61bd3ce85ac9f2d895af4658d14cdf4f050982b48bf3cdc7dd1475fa4453ffeb89fed242ce031dc921ce9b879aa3a8d737e12b33a3105333228d0669350d646a2030061d5400757045c1171bf77ef0700cbdd694606c9ecfdbe4f0e753e85bc948ab965dab88ea8096f1e273cba211a2acdb674e16b00a5e2099657708d25c68cf1746da32c63c183fde24299a27ceb49638eaa83182d15827c5e627b5398f2d518d

theorem strictVerticalCertificates : unit 18 (a0*s0+b0*t0) = true ∧
    unit 16 (a1*s1+b1*t1) = true ∧
    unit 16 (a2*s2+b2*t2) = true ∧
    unit 14 (a3*s3+b3*t3) = true ∧
    unit 101 (a4*s4+b4*t4) = true ∧
    unit 89 (a5*s5+b5*t5) = true ∧
    separate 67 44 [21, 1, 18, 51, 1] [[61, 53, 63, 45, 61], [22, 37, 32, 4, 61], [31, 3, 65, 27, 15], [0, 0, 21, 15, 63]] [9, 49, 4, 54, 9] [15, 23, 31, 50, 52, 6, 27] = true ∧
    separate 71 18 [22, 46, 52, 62, 1] [[62, 14, 62, 14, 6], [27, 62, 15, 13, 9], [61, 20, 6, 42, 5], [0, 0, 27, 65, 33]] [38, 49, 38, 49, 9] [65, 3, 11, 18, 35, 55, 4] = true ∧
    separate 67 27 [13, 66, 51, 21, 1] [[63, 60, 29, 57, 49], [59, 49, 5, 2, 57], [51, 19, 44, 59, 27], [0, 0, 7, 24, 10]] [4, 29, 26, 25, 14] [2, 52, 22, 33, 64, 65, 66] = true ∧
    separate 71 26 [39, 13, 9, 34, 1] [[42, 61, 35, 33, 37], [6, 53, 50, 8, 59], [11, 45, 16, 14, 70], [0, 0, 56, 60, 12]] [15, 25, 40, 6, 5] [61, 59, 25, 16, 20, 51, 11] = true := by decide

end RKCert.Portable.SDIRK8DepthNineNoVerticalEnds

#print axioms RKCert.Portable.SDIRK8DepthNineNoVerticalEnds.strictVerticalCertificates
