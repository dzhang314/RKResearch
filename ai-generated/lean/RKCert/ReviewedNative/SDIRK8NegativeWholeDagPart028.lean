module

public import RKCert.ReviewedNative.SDIRK8NegativeWholeDagPart027

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.WholeDag
open RKResearch.Certified.IntegerPolyRootReplay
open BivariateResidue
open RKResearch.Certified.Graded.NativePencilProjection
open Dag
set_option maxRecDepth 4096

def r0509 : Tensor := [[32,765,131]]
theorem read0509 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0509=evaluate z t r0509 :=
  read_reduced (f:=c0509) (b:=r0509) h (by decide)

def r0510 : Tensor := [[1133,131,17,655]]
theorem read0510 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0510=evaluate z t r0510 :=
  read_reduced (f:=c0510) (b:=r0510) h (by decide)

def r0511 : Tensor := [[64,970,376,740,97]]
theorem read0511 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0511=evaluate z t r0511 :=
  read_reduced (f:=c0511) (b:=r0511) h (by decide)

def r0512 : Tensor := [[1197,448,820,97,1116]]
theorem read0512 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0512=evaluate z t r0512 :=
  read_reduced (f:=c0512) (b:=r0512) h (by decide)

def r0513 : Tensor := [[],[1197,448,820,97,1116]]
theorem read0513 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0513=evaluate z t r0513 :=
  read_mul_of (f:=c0002) (k:=c0512) (a:=r0002) (b:=r0512) (c:=r0513) h (read0002 z t h) (read0512 z t h) (by decide)

def r0514 : Tensor := [[64,970,376,740,97],[1197,448,820,97,1116]]
theorem read0514 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0514=evaluate z t r0514 :=
  read_add_of (f:=c0511) (k:=c0513) (a:=r0511) (b:=r0513) (c:=r0514) h (read0511 z t h) (read0513 z t h) (by decide)

def r0515 : Tensor := [[],[64,970,376,740,97],[1197,448,820,97,1116]]
theorem read0515 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0515=evaluate z t r0515 :=
  read_mul_of (f:=c0002) (k:=c0514) (a:=r0002) (b:=r0514) (c:=r0515) h (read0002 z t h) (read0514 z t h) (by decide)

def r0516 : Tensor := [[1133,131,17,655],[64,970,376,740,97],[1197,448,820,97,1116]]
theorem read0516 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0516=evaluate z t r0516 :=
  read_add_of (f:=c0510) (k:=c0515) (a:=r0510) (b:=r0515) (c:=r0516) h (read0510 z t h) (read0515 z t h) (by decide)

def r0517 : Tensor := [[],[1133,131,17,655],[64,970,376,740,97],[1197,448,820,97,1116]]
theorem read0517 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0517=evaluate z t r0517 :=
  read_mul_of (f:=c0002) (k:=c0516) (a:=r0002) (b:=r0516) (c:=r0517) h (read0002 z t h) (read0516 z t h) (by decide)

def r0518 : Tensor := [[32,765,131],[1133,131,17,655],[64,970,376,740,97],[1197,448,820,97,1116]]
theorem read0518 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0518=evaluate z t r0518 :=
  read_add_of (f:=c0509) (k:=c0517) (a:=r0509) (b:=r0517) (c:=r0518) h (read0509 z t h) (read0517 z t h) (by decide)

def r0519 : Tensor := [[200,932,137,267,194]]
theorem read0519 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0519=evaluate z t r0519 :=
  read_reduced (f:=c0519) (b:=r0519) h (by decide)

def r0520 : Tensor := [[1053,449,28,30,898,291]]
theorem read0520 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0520=evaluate z t r0520 :=
  read_reduced (f:=c0520) (b:=r0520) h (by decide)

def r0521 : Tensor := [[40,1194,638,825,24,922]]
theorem read0521 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0521=evaluate z t r0521 :=
  read_reduced (f:=c0521) (b:=r0521) h (by decide)

def r0522 : Tensor := [[],[40,1194,638,825,24,922]]
theorem read0522 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0522=evaluate z t r0522 :=
  read_mul_of (f:=c0002) (k:=c0521) (a:=r0002) (b:=r0521) (c:=r0522) h (read0002 z t h) (read0521 z t h) (by decide)

def r0523 : Tensor := [[1053,449,28,30,898,291],[40,1194,638,825,24,922]]
theorem read0523 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0523=evaluate z t r0523 :=
  read_add_of (f:=c0520) (k:=c0522) (a:=r0520) (b:=r0522) (c:=r0523) h (read0520 z t h) (read0522 z t h) (by decide)

def r0524 : Tensor := [[],[1053,449,28,30,898,291],[40,1194,638,825,24,922]]
theorem read0524 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0524=evaluate z t r0524 :=
  read_mul_of (f:=c0002) (k:=c0523) (a:=r0002) (b:=r0523) (c:=r0524) h (read0002 z t h) (read0523 z t h) (by decide)

def r0525 : Tensor := [[200,932,137,267,194],[1053,449,28,30,898,291],[40,1194,638,825,24,922]]
theorem read0525 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0525=evaluate z t r0525 :=
  read_add_of (f:=c0519) (k:=c0524) (a:=r0519) (b:=r0524) (c:=r0525) h (read0519 z t h) (read0524 z t h) (by decide)

def r0526 : Tensor := [[],[200,932,137,267,194],[1053,449,28,30,898,291],[40,1194,638,825,24,922]]
theorem read0526 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0526=evaluate z t r0526 :=
  read_mul_of (f:=c0002) (k:=c0525) (a:=r0002) (b:=r0525) (c:=r0526) h (read0002 z t h) (read0525 z t h) (by decide)

def r0527 : Tensor := [[1133,131,17,655],[200,932,137,267,194],[1053,449,28,30,898,291],[40,1194,638,825,24,922]]
theorem read0527 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0527=evaluate z t r0527 :=
  read_add_of (f:=c0510) (k:=c0526) (a:=r0510) (b:=r0526) (c:=r0527) h (read0510 z t h) (read0526 z t h) (by decide)

def r0528 : Tensor := [[128,820,889,413,193,680,291]]
theorem read0528 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0528=evaluate z t r0528 :=
  read_reduced (f:=c0528) (b:=r0528) h (by decide)

def r0529 : Tensor := [[1181,1176,649,303,971,703,922]]
theorem read0529 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0529=evaluate z t r0529 :=
  read_reduced (f:=c0529) (b:=r0529) h (by decide)

def r0530 : Tensor := [[],[1181,1176,649,303,971,703,922]]
theorem read0530 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0530=evaluate z t r0530 :=
  read_mul_of (f:=c0002) (k:=c0529) (a:=r0002) (b:=r0529) (c:=r0530) h (read0002 z t h) (read0529 z t h) (by decide)

def r0531 : Tensor := [[128,820,889,413,193,680,291],[1181,1176,649,303,971,703,922]]
theorem read0531 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0531=evaluate z t r0531 :=
  read_add_of (f:=c0528) (k:=c0530) (a:=r0528) (b:=r0530) (c:=r0531) h (read0528 z t h) (read0530 z t h) (by decide)

def r0532 : Tensor := [[],[128,820,889,413,193,680,291],[1181,1176,649,303,971,703,922]]
theorem read0532 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0532=evaluate z t r0532 :=
  read_mul_of (f:=c0002) (k:=c0531) (a:=r0002) (b:=r0531) (c:=r0532) h (read0002 z t h) (read0531 z t h) (by decide)

def r0533 : Tensor := [[1053,449,28,30,898,291],[128,820,889,413,193,680,291],[1181,1176,649,303,971,703,922]]
theorem read0533 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0533=evaluate z t r0533 :=
  read_add_of (f:=c0520) (k:=c0532) (a:=r0520) (b:=r0532) (c:=r0533) h (read0520 z t h) (read0532 z t h) (by decide)

def r0534 : Tensor := [[],[1053,449,28,30,898,291],[128,820,889,413,193,680,291],[1181,1176,649,303,971,703,922]]
theorem read0534 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0534=evaluate z t r0534 :=
  read_mul_of (f:=c0002) (k:=c0533) (a:=r0002) (b:=r0533) (c:=r0534) h (read0002 z t h) (read0533 z t h) (by decide)

def r0535 : Tensor := [[64,970,376,740,97],[1053,449,28,30,898,291],[128,820,889,413,193,680,291],[1181,1176,649,303,971,703,922]]
theorem read0535 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0535=evaluate z t r0535 :=
  read_add_of (f:=c0511) (k:=c0534) (a:=r0511) (b:=r0534) (c:=r0535) h (read0511 z t h) (read0534 z t h) (by decide)

def r0536 : Tensor := [[8,877,188,364,121,340,291]]
theorem read0536 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0536=evaluate z t r0536 :=
  read_reduced (f:=c0536) (b:=r0536) h (by decide)

def r0537 : Tensor := [[],[8,877,188,364,121,340,291]]
theorem read0537 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0537=evaluate z t r0537 :=
  read_mul_of (f:=c0002) (k:=c0536) (a:=r0002) (b:=r0536) (c:=r0537) h (read0002 z t h) (read0536 z t h) (by decide)

def r0538 : Tensor := [[1181,1176,649,303,971,703,922],[8,877,188,364,121,340,291]]
theorem read0538 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0538=evaluate z t r0538 :=
  read_add_of (f:=c0529) (k:=c0537) (a:=r0529) (b:=r0537) (c:=r0538) h (read0529 z t h) (read0537 z t h) (by decide)

def r0539 : Tensor := [[],[1181,1176,649,303,971,703,922],[8,877,188,364,121,340,291]]
theorem read0539 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0539=evaluate z t r0539 :=
  read_mul_of (f:=c0002) (k:=c0538) (a:=r0002) (b:=r0538) (c:=r0539) h (read0002 z t h) (read0538 z t h) (by decide)

def r0540 : Tensor := [[40,1194,638,825,24,922],[1181,1176,649,303,971,703,922],[8,877,188,364,121,340,291]]
theorem read0540 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0540=evaluate z t r0540 :=
  read_add_of (f:=c0521) (k:=c0539) (a:=r0521) (b:=r0539) (c:=r0540) h (read0521 z t h) (read0539 z t h) (by decide)

def r0541 : Tensor := [[],[40,1194,638,825,24,922],[1181,1176,649,303,971,703,922],[8,877,188,364,121,340,291]]
theorem read0541 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0541=evaluate z t r0541 :=
  read_mul_of (f:=c0002) (k:=c0540) (a:=r0002) (b:=r0540) (c:=r0541) h (read0002 z t h) (read0540 z t h) (by decide)

def r0542 : Tensor := [[1197,448,820,97,1116],[40,1194,638,825,24,922],[1181,1176,649,303,971,703,922],[8,877,188,364,121,340,291]]
theorem read0542 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0542=evaluate z t r0542 :=
  read_add_of (f:=c0512) (k:=c0541) (a:=r0512) (b:=r0541) (c:=r0542) h (read0512 z t h) (read0541 z t h) (by decide)

def r0543 : Tensor := [[],[1197,448,820,97,1116],[40,1194,638,825,24,922],[1181,1176,649,303,971,703,922],[8,877,188,364,121,340,291]]
theorem read0543 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0543=evaluate z t r0543 :=
  read_mul_of (f:=c0002) (k:=c0542) (a:=r0002) (b:=r0542) (c:=r0543) h (read0002 z t h) (read0542 z t h) (by decide)

def r0544 : Tensor := [[64,970,376,740,97],[1037,897,848,127,801,291],[168,801,314,25,217,389,291],[1149,1139,85,606,729,193,631],[8,877,188,364,121,340,291]]
theorem read0544 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0544=evaluate z t r0544 :=
  read_add_of (f:=c0535) (k:=c0543) (a:=r0535) (b:=r0543) (c:=r0544) h (read0535 z t h) (read0543 z t h) (by decide)

def r0545 : Tensor := [[],[64,970,376,740,97],[1037,897,848,127,801,291],[168,801,314,25,217,389,291],[1149,1139,85,606,729,193,631],[8,877,188,364,121,340,291]]
theorem read0545 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0545=evaluate z t r0545 :=
  read_mul_of (f:=c0002) (k:=c0544) (a:=r0002) (b:=r0544) (c:=r0545) h (read0002 z t h) (read0544 z t h) (by decide)

def r0546 : Tensor := [[1133,131,17,655],[264,689,513,1007,291],[877,133,876,157,486,582],[208,782,952,850,241,98,291],[1149,1139,85,606,729,193,631],[8,877,188,364,121,340,291]]
theorem read0546 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0546=evaluate z t r0546 :=
  read_add_of (f:=c0527) (k:=c0545) (a:=r0527) (b:=r0545) (c:=r0546) h (read0527 z t h) (read0545 z t h) (by decide)

def r0547 : Tensor := [unpackResidue 65536 0 70 0x7403ee02fb04600452045f00be035d046c01fc02e2033d04b5024c03b2047e006600de001c01260257045f038803df010e00100391035003e2030a007b0095030d03500494023b036f0233020300c0008b04800292045200cc005e02fc0069027d00a401630467001702f3011f02ef0075011c0203017900110487010b0119020e02bd02b802e3013b0394,unpackResidue 65536 0 70 0x33f039f018d04a4040e00e3044904b9032200d1048e016c000c048f02bb03de01dd01e6016300c90336038d036c01d10138012303770368002a04a0016a00fb001802ed03cb04bb042d00f7041d014302f0018503b90439043201a2023902970244014303f3046e01480486026502520056046500070115026702cd035700c30339019904430384034c041c,unpackResidue 65536 0 70 0x3f6043502fe00d8048e041602330399023001a603b8049303b303870058030e03c0004d002001f000d8024e04a2038c030e046703ce019702a8027a03d20148003c029002f102b403da026f0172040c0328021702ee020d03a9006a0121047a020600de030a02550123034d03bc033f01c102940142038100e10126039e02e302f604b80425038901200429,unpackResidue 65536 0 70 0x37500c00284034d02a70234026700de03bc042c04a8022301cb03840309042c01d30481026a00770303034200b904ac048c048f007a000d03e003ed040c00a4034804b80308031402e50226015b048f02220267019c00130285014e025501c00498025802da0294009402c700fd024e02ad0162030d012a01c10494048202cd005b01f302ed016603b902eb,unpackResidue 65536 0 70 0x17e0069015503590103004804770222017400ba00b203b5004d03bd0359031a02e0009d025c007f04a102c402a503b7004d02c3035b04680421030e034b002600df0151029701ff017302eb0227048202880137000a02ee04900394036700e7042600dc0086000a006f049a045801c3028a020f00e5034e0437013f0365021800b7011b0375049b02880207,unpackResidue 65536 0 70 0x20d0241015d03cd011a036a0415034c001e012f0389004d016400190030010802990076046002130116024700f803b001d9018804b1042600980154004f002d02dc00b0021a021d004004ac025900c602c6006b028f027201be02a401f90464038d033f023701a3032f010b04aa0304020802b301020037017e022d02aa010a0357011c026603d400a70093]
def w0547 : IdealWitness := ⟨[[1017,407,409,426,168,231],[908,324,544,1002,620,721],[821,1152,878,436,691,521],[86,663,754,504,120,506],[989,935,664,881,1187,112],[25,958,1183,881,452,1197]],[[8,877,188,364,121,340,291]],[unpackResidue 65536 32768 76 0x7f557da17cd27b5c797275cc736373ab747d72a6736476c37221751274b373f274ff75a77800787c76cd77cf75af73ca72b3715c72cb747d742876bd7713778577237719787c76db783675ca75e87864745278377653752e75af753274ce763c769078a07aa2792479b97b4b7a6778f37ae376877b92796e7b5978cb787e77a47894787175bc747f756973e4748f748177e477597a577f4e,unpackResidue 65536 32768 76 0x7f4b7cbc7b4277977525723c70d46fc671eb6faf7280713e6efa700071216ebf729e7204757374e67347729170b36f4c719e711271987208720c72fb7301713c715c714b734371f974f07219760274987420736d72dc71c6714c71e172ac771675ed76f677de783a76b6771d75a577177a6978ce781e7995793d77b07676737e72b972e96f376f276fad6d8271247325773377fa7c547f65,unpackResidue 65536 32768 76 0x7ef67c5e7b1679d875bf6f376f5670106f8f6f316f56712370a370656ed56f3b70dc72a6741f7571776773f67347715570486de26e536eae72967230714d7081727d7139739e7271733c71277286739a7282728b702471e66cc56ee9703570ad7332758e783576657665760576ae752676a67711796677f97984768273597360735a6eee6e4d6e0f6f8d6a796e5770897445765879807f6d,unpackResidue 65536 32768 76 0x7f147d1b7d897b0777cf747975d2739c746d72db7506737873c87305734f7500761076cf77ff78917823776774c87524730b74e07395763275d074ed75617766781777c079cd780e788c76c976ca76a7789b767e78b67476769c77a277a776c079847be77a847bf6786379ad7825788176a3797779427c6379cb7a3777ed77df7696743074e374d1726b736c7524762f793d7b0a7dc17fee,unpackResidue 65536 32768 76 0x7f817e8e7b277946777672286fb071d9714b714d724870b0706d70376d106c8c717c718a7320748d74877481725a6eb86e566e8470396f39710f703a727470c573306fc9712171dd70087113708871e66ff7714d6e89716c6df86d806fcb717b7129737075c57558759e72a7731b756a762174d57a0d7823774b7a187587735772b171756fa96d316e4b6d0e6e4c70b6760e75a57bb07f57,unpackResidue 65536 32768 76 0x7fbe7c6a7b33775f7306705172be6d2a7068724572a57251715b6e466fbb70d9719e75d0744f765e740772c070266bcd6b506f566db370296e7d6fab702a701c6f9271aa757e6f75735071fa75cb7208716c717a71636f416bc66f21702d711773d4783a74fd76fa741a778c76847585760079937b7b797e7a0c74c1751b7409717f70386ff1702b6d166e7f71a074e777377b027f077ffc]⟩
theorem read0547 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0547=evaluate z t r0547 :=
  read_mul_of_packed (f:=c0002) (k:=c0546) (a:=r0002) (b:=r0546) (c:=r0547) (stride:=76) (base:=2^32) (w:=w0547) h (read0002 z t h) (read0546 z t h) (by decide)

def r0548 : Tensor := [unpackResidue 65536 0 70 0x7403ee02fb04600452045f00be035d046c01fc02e2033d04b5024c03b2047e006600de001c01260257045f038803df010e00100391035003e2030a007b0095030d03500494023b036f0233020300c0008b04800292045200cc005e02fc0069027d00a401630467001702f3011f02ef0075011c0203017900110487010b0119020e02bd02b80366043803b4,unpackResidue 65536 0 70 0x33f039f018d04a4040e00e3044904b9032200d1048e016c000c048f02bb03de01dd01e6016300c90336038d036c01d10138012303770368002a04a0016a00fb001802ed03cb04bb042d00f7041d014302f0018503b90439043201a2023902970244014303f3046e01480486026502520056046500070115026702cd035700c3033901990215039503cf03cc,unpackResidue 65536 0 70 0x3f6043502fe00d8048e041602330399023001a603b8049303b303870058030e03c0004d002001f000d8024e04a2038c030e046703ce019702a8027a03d20148003c029002f102b403da026f0172040c0328021702ee020d03a9006a0121047a020600de030a02550123034d03bc033f01c102940142038100e10126039e02e302f6005c024c0044002d0469,unpackResidue 65536 0 70 0x37500c00284034d02a70234026700de03bc042c04a8022301cb03840309042c01d30481026a00770303034200b904ac048c048f007a000d03e003ed040c00a4034804b80308031402e50226015b048f02220267019c00130285014e025501c00498025802da0294009402c700fd024e02ad0162030d012a01c10494048202cd005b0192034e049a00bc02db,unpackResidue 65536 0 70 0x17e0069015503590103004804770222017400ba00b203b5004d03bd0359031a02e0009d025c007f04a102c402a503b7004d02c3035b04680421030e034b002600df0151029701ff017302eb0227048202880137000a02ee04900394036700e7042600dc0086000a006f049a045801c3028a020f00e5034e0437013f0365021800b7011b0375049b02880207,unpackResidue 65536 0 70 0x20d0241015d03cd011a036a0415034c001e012f0389004d016400190030010802990076046002130116024700f803b001d9018804b1042600980154004f002d02dc00b0021a021d004004ac025900c602c6006b028f027201be02a401f90464038d033f023701a3032f010b04aa0304020802b301020037017e022d02aa010a0357011c026603d400a70093]
theorem read0548 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0548=evaluate z t r0548 :=
  read_add_of (f:=c0518) (k:=c0547) (a:=r0518) (b:=r0547) (c:=r0548) h (read0518 z t h) (read0547 z t h) (by decide)

def r0549 : Tensor := [[20,957,672]]
theorem read0549 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0549=evaluate z t r0549 :=
  read_reduced (f:=c0549) (b:=r0549) h (by decide)

def r0550 : Tensor := [[1163,768,615,262]]
theorem read0550 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0550=evaluate z t r0550 :=
  read_reduced (f:=c0550) (b:=r0550) h (by decide)

def r0551 : Tensor := [[40,381,188,296,934]]
theorem read0551 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0551=evaluate z t r0551 :=
  read_reduced (f:=c0551) (b:=r0551) h (by decide)

def r0552 : Tensor := [[1203,256,410,524,279]]
theorem read0552 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0552=evaluate z t r0552 :=
  read_reduced (f:=c0552) (b:=r0552) h (by decide)

def r0553 : Tensor := [[],[1203,256,410,524,279]]
theorem read0553 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0553=evaluate z t r0553 :=
  read_mul_of (f:=c0002) (k:=c0552) (a:=r0002) (b:=r0552) (c:=r0553) h (read0002 z t h) (read0552 z t h) (by decide)

def r0554 : Tensor := [[40,381,188,296,934],[1203,256,410,524,279]]
theorem read0554 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0554=evaluate z t r0554 :=
  read_add_of (f:=c0551) (k:=c0553) (a:=r0551) (b:=r0553) (c:=r0554) h (read0551 z t h) (read0553 z t h) (by decide)

def r0555 : Tensor := [[],[40,381,188,296,934],[1203,256,410,524,279]]
theorem read0555 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0555=evaluate z t r0555 :=
  read_mul_of (f:=c0002) (k:=c0554) (a:=r0002) (b:=r0554) (c:=r0555) h (read0002 z t h) (read0554 z t h) (by decide)

def r0556 : Tensor := [[1163,768,615,262],[40,381,188,296,934],[1203,256,410,524,279]]
theorem read0556 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0556=evaluate z t r0556 :=
  read_add_of (f:=c0550) (k:=c0555) (a:=r0550) (b:=r0555) (c:=r0556) h (read0550 z t h) (read0555 z t h) (by decide)

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.WholeDag
