module

public import RKCert.ReviewedNative.SDIRK8NegativeWholeDagPart028

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.WholeDag
open RKResearch.Certified.IntegerPolyRootReplay
open BivariateResidue
open RKResearch.Certified.Graded.NativePencilProjection
open Dag
set_option maxRecDepth 4096

def r0557 : Tensor := [[],[1163,768,615,262],[40,381,188,296,934],[1203,256,410,524,279]]
theorem read0557 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0557=evaluate z t r0557 :=
  read_mul_of (f:=c0002) (k:=c0556) (a:=r0002) (b:=r0556) (c:=r0557) h (read0002 z t h) (read0556 z t h) (by decide)

def r0558 : Tensor := [[20,957,672],[1163,768,615,262],[40,381,188,296,934],[1203,256,410,524,279]]
theorem read0558 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0558=evaluate z t r0558 :=
  read_add_of (f:=c0549) (k:=c0557) (a:=r0549) (b:=r0557) (c:=r0558) h (read0549 z t h) (read0557 z t h) (by decide)

def r0559 : Tensor := [[1163,800,167,393]]
theorem read0559 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0559=evaluate z t r0559 :=
  read_reduced (f:=c0559) (b:=r0559) h (by decide)

def r0560 : Tensor := [[125,106,806,609,97]]
theorem read0560 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0560=evaluate z t r0560 :=
  read_reduced (f:=c0560) (b:=r0560) h (by decide)

def r0561 : Tensor := [[1113,1187,984,388,358,97]]
theorem read0561 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0561=evaluate z t r0561 :=
  read_reduced (f:=c0561) (b:=r0561) h (by decide)

def r0562 : Tensor := [[25,493,767,1150,103,1116]]
theorem read0562 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0562=evaluate z t r0562 :=
  read_reduced (f:=c0562) (b:=r0562) h (by decide)

def r0563 : Tensor := [[],[25,493,767,1150,103,1116]]
theorem read0563 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0563=evaluate z t r0563 :=
  read_mul_of (f:=c0002) (k:=c0562) (a:=r0002) (b:=r0562) (c:=r0563) h (read0002 z t h) (read0562 z t h) (by decide)

def r0564 : Tensor := [[1113,1187,984,388,358,97],[25,493,767,1150,103,1116]]
theorem read0564 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0564=evaluate z t r0564 :=
  read_add_of (f:=c0561) (k:=c0563) (a:=r0561) (b:=r0563) (c:=r0564) h (read0561 z t h) (read0563 z t h) (by decide)

def r0565 : Tensor := [[],[1113,1187,984,388,358,97],[25,493,767,1150,103,1116]]
theorem read0565 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0565=evaluate z t r0565 :=
  read_mul_of (f:=c0002) (k:=c0564) (a:=r0002) (b:=r0564) (c:=r0565) h (read0002 z t h) (read0564 z t h) (by decide)

def r0566 : Tensor := [[125,106,806,609,97],[1113,1187,984,388,358,97],[25,493,767,1150,103,1116]]
theorem read0566 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0566=evaluate z t r0566 :=
  read_add_of (f:=c0560) (k:=c0565) (a:=r0560) (b:=r0565) (c:=r0566) h (read0560 z t h) (read0565 z t h) (by decide)

def r0567 : Tensor := [[],[125,106,806,609,97],[1113,1187,984,388,358,97],[25,493,767,1150,103,1116]]
theorem read0567 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0567=evaluate z t r0567 :=
  read_mul_of (f:=c0002) (k:=c0566) (a:=r0002) (b:=r0566) (c:=r0567) h (read0002 z t h) (read0566 z t h) (by decide)

def r0568 : Tensor := [[1163,800,167,393],[125,106,806,609,97],[1113,1187,984,388,358,97],[25,493,767,1150,103,1116]]
theorem read0568 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0568=evaluate z t r0568 :=
  read_add_of (f:=c0559) (k:=c0567) (a:=r0559) (b:=r0567) (c:=r0568) h (read0559 z t h) (read0567 z t h) (by decide)

def r0569 : Tensor := [[40,301,319,313,376]]
theorem read0569 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0569=evaluate z t r0569 :=
  read_reduced (f:=c0569) (b:=r0569) h (by decide)

def r0570 : Tensor := [[1113,110,946,149,1098,194]]
theorem read0570 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0570=evaluate z t r0570 :=
  read_reduced (f:=c0570) (b:=r0570) h (by decide)

def r0571 : Tensor := [[80,1175,287,921,988,898,752]]
theorem read0571 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0571=evaluate z t r0571 :=
  read_reduced (f:=c0571) (b:=r0571) h (by decide)

def r0572 : Tensor := [[1193,712,912,274,158,24,461]]
theorem read0572 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0572=evaluate z t r0572 :=
  read_reduced (f:=c0572) (b:=r0572) h (by decide)

def r0573 : Tensor := [[],[1193,712,912,274,158,24,461]]
theorem read0573 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0573=evaluate z t r0573 :=
  read_mul_of (f:=c0002) (k:=c0572) (a:=r0002) (b:=r0572) (c:=r0573) h (read0002 z t h) (read0572 z t h) (by decide)

def r0574 : Tensor := [[80,1175,287,921,988,898,752],[1193,712,912,274,158,24,461]]
theorem read0574 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0574=evaluate z t r0574 :=
  read_add_of (f:=c0571) (k:=c0573) (a:=r0571) (b:=r0573) (c:=r0574) h (read0571 z t h) (read0573 z t h) (by decide)

def r0575 : Tensor := [[],[80,1175,287,921,988,898,752],[1193,712,912,274,158,24,461]]
theorem read0575 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0575=evaluate z t r0575 :=
  read_mul_of (f:=c0002) (k:=c0574) (a:=r0002) (b:=r0574) (c:=r0575) h (read0002 z t h) (read0574 z t h) (by decide)

def r0576 : Tensor := [[1113,110,946,149,1098,194],[80,1175,287,921,988,898,752],[1193,712,912,274,158,24,461]]
theorem read0576 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0576=evaluate z t r0576 :=
  read_add_of (f:=c0570) (k:=c0575) (a:=r0570) (b:=r0575) (c:=r0576) h (read0570 z t h) (read0575 z t h) (by decide)

def r0577 : Tensor := [[],[1113,110,946,149,1098,194],[80,1175,287,921,988,898,752],[1193,712,912,274,158,24,461]]
theorem read0577 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0577=evaluate z t r0577 :=
  read_mul_of (f:=c0002) (k:=c0576) (a:=r0002) (b:=r0576) (c:=r0577) h (read0002 z t h) (read0576 z t h) (by decide)

def r0578 : Tensor := [[40,301,319,313,376],[1113,110,946,149,1098,194],[80,1175,287,921,988,898,752],[1193,712,912,274,158,24,461]]
theorem read0578 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0578=evaluate z t r0578 :=
  read_add_of (f:=c0569) (k:=c0577) (a:=r0569) (b:=r0577) (c:=r0578) h (read0569 z t h) (read0577 z t h) (by decide)

def r0579 : Tensor := [[1203,288,951,917,837]]
theorem read0579 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0579=evaluate z t r0579 :=
  read_reduced (f:=c0579) (b:=r0579) h (by decide)

def r0580 : Tensor := [[25,429,1010,774,576,1019]]
theorem read0580 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0580=evaluate z t r0580 :=
  read_reduced (f:=c0580) (b:=r0580) h (by decide)

def r0581 : Tensor := [[1193,736,240,257,619,776,461]]
theorem read0581 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0581=evaluate z t r0581 :=
  read_reduced (f:=c0581) (b:=r0581) h (by decide)

def r0582 : Tensor := [[5,1005,654,461,576,728,752]]
theorem read0582 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0582=evaluate z t r0582 :=
  read_reduced (f:=c0582) (b:=r0582) h (by decide)

def r0583 : Tensor := [[],[5,1005,654,461,576,728,752]]
theorem read0583 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0583=evaluate z t r0583 :=
  read_mul_of (f:=c0002) (k:=c0582) (a:=r0002) (b:=r0582) (c:=r0583) h (read0002 z t h) (read0582 z t h) (by decide)

def r0584 : Tensor := [[1193,736,240,257,619,776,461],[5,1005,654,461,576,728,752]]
theorem read0584 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0584=evaluate z t r0584 :=
  read_add_of (f:=c0581) (k:=c0583) (a:=r0581) (b:=r0583) (c:=r0584) h (read0581 z t h) (read0583 z t h) (by decide)

def r0585 : Tensor := [[],[1193,736,240,257,619,776,461],[5,1005,654,461,576,728,752]]
theorem read0585 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0585=evaluate z t r0585 :=
  read_mul_of (f:=c0002) (k:=c0584) (a:=r0002) (b:=r0584) (c:=r0585) h (read0002 z t h) (read0584 z t h) (by decide)

def r0586 : Tensor := [[25,429,1010,774,576,1019],[1193,736,240,257,619,776,461],[5,1005,654,461,576,728,752]]
theorem read0586 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0586=evaluate z t r0586 :=
  read_add_of (f:=c0580) (k:=c0585) (a:=r0580) (b:=r0585) (c:=r0586) h (read0580 z t h) (read0585 z t h) (by decide)

def r0587 : Tensor := [[],[25,429,1010,774,576,1019],[1193,736,240,257,619,776,461],[5,1005,654,461,576,728,752]]
theorem read0587 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0587=evaluate z t r0587 :=
  read_mul_of (f:=c0002) (k:=c0586) (a:=r0002) (b:=r0586) (c:=r0587) h (read0002 z t h) (read0586 z t h) (by decide)

def r0588 : Tensor := [[1203,288,951,917,837],[25,429,1010,774,576,1019],[1193,736,240,257,619,776,461],[5,1005,654,461,576,728,752]]
theorem read0588 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0588=evaluate z t r0588 :=
  read_add_of (f:=c0579) (k:=c0587) (a:=r0579) (b:=r0587) (c:=r0588) h (read0579 z t h) (read0587 z t h) (by decide)

def r0589 : Tensor := [[],[1203,288,951,917,837],[25,429,1010,774,576,1019],[1193,736,240,257,619,776,461],[5,1005,654,461,576,728,752]]
theorem read0589 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0589=evaluate z t r0589 :=
  read_mul_of (f:=c0002) (k:=c0588) (a:=r0002) (b:=r0588) (c:=r0589) h (read0002 z t h) (read0588 z t h) (by decide)

def r0590 : Tensor := [[40,301,319,313,376],[1103,398,684,1066,722,194],[105,391,84,482,351,704,752],[1173,235,1152,531,777,800,922],[5,1005,654,461,576,728,752]]
theorem read0590 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0590=evaluate z t r0590 :=
  read_add_of (f:=c0578) (k:=c0589) (a:=r0578) (b:=r0589) (c:=r0590) h (read0578 z t h) (read0589 z t h) (by decide)

def r0591 : Tensor := [[],[40,301,319,313,376],[1103,398,684,1066,722,194],[105,391,84,482,351,704,752],[1173,235,1152,531,777,800,922],[5,1005,654,461,576,728,752]]
theorem read0591 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0591=evaluate z t r0591 :=
  read_mul_of (f:=c0002) (k:=c0590) (a:=r0002) (b:=r0590) (c:=r0591) h (read0002 z t h) (read0590 z t h) (by decide)

def r0592 : Tensor := [[1163,800,167,393],[165,407,1125,922,473],[1003,372,455,241,1080,291],[130,884,851,419,454,607,752],[1173,235,1152,531,777,800,922],[5,1005,654,461,576,728,752]]
theorem read0592 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0592=evaluate z t r0592 :=
  read_add_of (f:=c0568) (k:=c0591) (a:=r0568) (b:=r0591) (c:=r0592) h (read0568 z t h) (read0591 z t h) (by decide)

def r0593 : Tensor := [unpackResidue 65536 0 70 0x2600de01d2029500df0312038402180204031204b1042000e30206009701dd034a0353007203aa01dd047b03f400fc046801e803a2011f03cd03aa02450340017b017100410000018101d503cf030e004b0043001203fb02d7046e0368044f01ae041d0031027e0493045101120474012f01d1039f018504b50216027001b60143048a020b047304a9016f,unpackResidue 65536 0 70 0x2ff0011033c0464001802ee0439012b03d0028d03c8025d01b602b10241010f01b203b50047045b0160000700d7041801f3046300240446006100b303b60454028504b6022503a602fa01c800c700ac04510188019e01ff046202d801300027023a04bc012c02200239021e0061042c048f02cd03d20032001a045e027e014204b30083007e0291047d01de,unpackResidue 65536 0 70 0x344025a00e9002201b2026f040e046a02f5040f02b9028f01e5037500ad04bc00810194044602cf04510400033a02a8008d01d5020500860378030f03fe037d034e0326038b03a4002a000701650066030203310492042303320165006800da02960266023001080236028a019503ad03f2029c02f5004802ae01fb001a003a011401d7034d011103680497,unpackResidue 65536 0 70 0x16d0358017902d10389017e033500a7020c0297025b03f502cc0007005b0340025c03c400a90444048b03d00408023a0170018b0386037603f200c60489019301fa017403d401540093039c019000b90312018f022b029d02f400e20112014700bd0116026904a60193001a00ad01f6000702090249047602e0016701b102f0048c042d04b903f9047003e8,unpackResidue 65536 0 70 0x2a8049900980456037e00f6007c01e30076047600fb04b500b50456011100120315006702790446041701d403e9035a029100bf0438030b030b034b010f00f003cb001a020901650015031103a00391048602bd03fd00a4023a011400750476023500880223037c046904bc01cb00730335004701b4032d016d02510376041e00c2038d0317034900890143,unpackResidue 65536 0 70 0x495021d01ea022e0293030902430028036c00ee032902e40007015801ca037100b600ab024001a3037e01e0009d00c602840168030c017d02db029201590010045103b9023d017a02c9020403ae047802de007402030180028e00380061001f0370003e0284013303c40047038101040089023400c90001019e03860196044003b70140008c003d000b00fb]
def w0593 : IdealWitness := ⟨[[1065,872,111,1179,652,722],[377,552,595,339,392,967],[1112,483,388,709,663,867],[152,943,85,792,380,253],[691,1061,31,210,777,56],[73,1161,928,572,633,1205]],[[5,1005,654,461,576,728,752]],[unpackResidue 65536 32768 76 0x7e4679e076d173b371176a8969456aa36bb967776bff6bd767206c3c6b1c6c686daa706d727a715c6e0e6df36a6968b9671b670c6a5e6be66bb16ff67011724d70a7700e71416f1371cc6c1071026eb86e096f3c6dd86b966d3f6cc36dac7035703474b2757e752b73877796733576cc74b17211759773f6755e72ed718a704771f4717e6b756c366b746a626ae96f3c74ac745b79987f48,unpackResidue 65536 32768 76 0x7e2d7a62788d7641716c6f9470726de76e416fb06efd6eac6c516d516f1b6db66f436f43714c712a6fcb6f836d7a6dff70f47182701c70ac70b2710e70716da36c2c6e39716c6f77716671fe74bf727c7176708b7298707e7029728473e1748174e576c37470760c759774ba745d74c377a477b9746d765077b3759a72a5726f71396fe56e2b6f4d6cc26bec721c74fd75c778727dec7fc0,unpackResidue 65536 32768 76 0x7d51787776f575c170ee6b276b2a6d0d6e196a776b646e2b6b466e1b6b176c066f267079719c736e7344701c6f366e776dcf6b7b6a6e6bd06e456f546da56e436ffa6cc46dfd6d98717d6bec6f5d70426ece6d5f6a7d6cc268846c766c56702070517207745b73a3719e73af72c772d3761a72a0744b7435747d70fe6ead703b6e4f6c4a687e6ac76c50676b6ba86f227639761278897f3e,unpackResidue 65536 32768 76 0x7d9f7be27b0c78337538708c70f870f16e396c9a70da6cb46f186f976e767255723573a673fb7404747d738c71a772086f3a6fea6f6071cf715f71ca721d76f876a874de7596765675bf71ee73d7729c771d73f775a271f375a573f675e3760a7726799f7a06792f74f574f672b575eb71ed7491778b7901763b77e5754873d473a4710f6fef712f6f4070c67063751a791679457d227fe4,unpackResidue 65536 32768 76 0x7eb87d2b7a147a3c799c74c5738475b17410732b733f709072ca71216cef6de3711a70b1713d72bd740875f3735c71006fc5708970dc708f71a072b672e4719b71226ebf6f876fcf6d686e766fb06ea56f4b6f586fdd71526f686e3c70746fbb6ed670a772d67320732a70eb7104748871d672cc779374e7768779f275bb737673eb73a871cb70ef707a70a9712e7540770e76177c927f8a,unpackResidue 65536 32768 76 0x7f577c0978ce74ff6fff6dbc70a56bdd6d1670cd70256f366e796b466cc16daa6f62732870e2718a6f946f256c48669c66a76ac469176a2e68fa6b7e6ba76b616a656d9171496c086f506e7973476dc76dd86bfc6dc06adf66ed6a126c666c336fa0754871ef7312707073cc740c73f67172774278b8769d7632733c7293719c6ff66dc46d8c6e736c016cb77077758e76e97a137eb27ff4]⟩
theorem read0593 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0593=evaluate z t r0593 :=
  read_mul_of_packed (f:=c0002) (k:=c0592) (a:=r0002) (b:=r0592) (c:=r0593) (stride:=76) (base:=2^32) (w:=w0593) h (read0002 z t h) (read0592 z t h) (by decide)

def r0594 : Tensor := [unpackResidue 65536 0 70 0x2600de01d2029500df0312038402180204031204b1042000e30206009701dd034a0353007203aa01dd047b03f400fc046801e803a2011f03cd03aa02450340017b017100410000018101d503cf030e004b0043001203fb02d7046e0368044f01ae041d0031027e0493045101120474012f01d1039f018504b50216027001b60143048a020b025603a90183,unpackResidue 65536 0 70 0x2ff0011033c0464001802ee0439012b03d0028d03c8025d01b602b10241010f01b203b50047045b0160000700d7041801f3046300240446006100b303b60454028504b6022503a602fa01c800c700ac04510188019e01ff046202d801300027023a04bc012c02200239021e0061042c048f02cd03d20032001a045e027e014204b300830184003b02c001ac,unpackResidue 65536 0 70 0x344025a00e9002201b2026f040e046a02f5040f02b9028f01e5037500ad04bc00810194044602cf04510400033a02a8008d01d5020500860378030f03fe037d034e0326038b03a4002a000701650066030203310492042303320165006800da02960266023001080236028a019503ad03f2029c02f5004802ae01fb001a003a011400c0047501cd00280002,unpackResidue 65536 0 70 0x16d0358017902d10389017e033500a7020c0297025b03f502cc0007005b0340025c03c400a90444048b03d00408023a0170018b0386037603f200c60489019301fa017403d401540093039c019000b90312018f022b029d02f400e20112014700bd0116026904a60193001a00ad01f6000702090249047602e0016701b102f0048c0087020800d600b303de,unpackResidue 65536 0 70 0x2a8049900980456037e00f6007c01e30076047600fb04b500b50456011100120315006702790446041701d403e9035a029100bf0438030b030b034b010f00f003cb001a020901650015031103a00391048602bd03fd00a4023a011400750476023500880223037c046904bc01cb00730335004701b4032d016d02510376041e00c2038d0317034900890143,unpackResidue 65536 0 70 0x495021d01ea022e0293030902430028036c00ee032902e40007015801ca037100b600ab024001a3037e01e0009d00c602840168030c017d02db029201590010045103b9023d017a02c9020403ae047802de007402030180028e00380061001f0370003e0284013303c40047038101040089023400c90001019e03860196044003b70140008c003d000b00fb]
theorem read0594 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0594=evaluate z t r0594 :=
  read_add_of (f:=c0558) (k:=c0593) (a:=r0558) (b:=r0593) (c:=r0594) h (read0558 z t h) (read0593 z t h) (by decide)

def r0595 : Tensor := [unpackResidue 65536 0 70 0x4e0310012901cb0373014d01f70145026803a702ee03da03d20046031b02a101d9024804670239007a04a1045102e3016302e504ac02310015041d02f30212019201df0453023b01ee005e02f1026f0040043d0280005702b200ad045100d700cf0144013201e90041035f000d033804030408032104b1001902710358042000cb02f000ad0110008f0231,unpackResidue 65536 0 70 0x40038e030e004003f602b20010038e040f030100c603cc031301de007a02cf002b02ee011c012b01d60386029502760402017d035303df048603ed02710164025002f401a60115013303ec03560097035c04ba021b023a048d038701090270000a014402c7024e03cc0268020402e30084019800f200e3024d032c00d9043e034301160091035a010f0220,unpackResidue 65536 0 70 0xb201db021500b602dc01a702e203ec03f8025400ff020401ce00120468030f033f0376009703de0144030b016800e40281029201c9011103ed04280491028801ab0427042303cd03b00268000d03a6002603a3031902a7007703c200b903a0042d033500da014d03aa00c30227044f028c04b5030a033902f003e8038402a901e204590294033400050467,unpackResidue 65536 0 70 0x2080225010b007c03db00b603ef003701b00195024d02eb03bc037d02ae00ec043400bd01c100f00335042f016e0272031c030401b1015404ab0327044003ce014e034403f101c002520347048803d603cd00d8042e0233044e006c0143007903db0142007102ab03be02ad0050005802a6041600c40171039e032d02d1049a008c010b014603c4000903ba,unpackResidue 65536 0 70 0x393008d00bd03c00242040f03fb003f00fe0101047403bd04550424024803080488003604a000f6008a00f00379005d0279020403e0015d01160480023c03f301d10137008e009a015e0497034400f102bf033700ca024a0256028002f2012e01f100540320014b00c3049b028d0150041201c803ee002102ca03ab04ac02b704b2024b005e015201ff00c4,unpackResidue 65536 0 70 0x23500240430019f0344006101d20324016f004100600226015d037e0323025401e304880220007002550067005b02ea0412002001a502a9027a037f03b3001d034801b4049a00a3023402a80368010b04a504b4008c00f203ed026c01980445001d030104700070042800c401290200017f007f00390036049d036401140187045d049901da0397009c0455]
theorem read0595 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0595=evaluate z t r0595 :=
  read_sub_of (f:=c0548) (k:=c0594) (a:=r0548) (b:=r0594) (c:=r0595) h (read0548 z t h) (read0594 z t h) (by decide)

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.WholeDag
