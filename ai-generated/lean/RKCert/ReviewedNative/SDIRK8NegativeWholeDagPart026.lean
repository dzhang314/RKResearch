module

public import RKCert.ReviewedNative.SDIRK8NegativeWholeDagPart025

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.WholeDag
open RKResearch.Certified.IntegerPolyRootReplay
open BivariateResidue
open RKResearch.Certified.Graded.NativePencilProjection
open Dag
set_option maxRecDepth 4096

def r0419 : Tensor := [unpackResidue 65536 0 70 0x2a003f1032d004502cb022203330007001f02cd017f00bc02b1012b03da0299037a03030026016e02d200ba0192002b03c9045a03f2040d012a03a903ac043103fd03a70279037001e7030401fe01d203b501c10290047c041a00ca02a2034a0353046101b50342002c01bf009b03960434003d0185000502de048c0399019c04b103c503cf02fd038b016f,unpackResidue 65536 0 70 0x1f03ef045801fa01f9045203c6036e04b403da02fb02120077025a03980111043300f00380049e0370027302b2027301d5000e00c900aa01ac02100113036c022c038700fb02a904100305015f0307049a00d604af02450197002d0371009703ff009d01dd00ae0186028603510293026b020002c300b003d40410042a00e40337038d02a70388026b0337,unpackResidue 65536 0 70 0x146034600bb021a002702e7028402fe02c303e9011e01660381049f00350032018c030d020503d103d301d1024a03dd029f044e01b8028a004300860347044000dd0437025b02a200840445013c026e03dc02c30316032b02bb049800c2009300a5023803ff005c023b049502720101007f0360041d038e0384030503b0010502d0011b0365034201220042,unpackResidue 65536 0 70 0x2a101bb023602ae03a9000001ee0092035c005101ca01ae035f000a02c6002f037b026401c4022901d90286002c012d00bd00480347023503f803fc0402041302ad012103e6033f03ae038d0090029b0167032601bd02490357043c049200b7009800d70181030f03e3028602df0086012e039a0278015704830063044b02c401400215017a00be01600043,unpackResidue 65536 0 70 0x295017800e701b500f90149023a014504520161025200d803a2014c011c000202a6023a03f0022003bf034a03df03b602b7047a017102ef032f015a026101070045031701ff0441039b02e401a9048b00c602470290001b005d0255041f005b02e30250022a03ee015002a6044d0311020300c001d100d500c700f002ce03b6031e03640254016d027f0469,unpackResidue 65536 0 70 0x1cb027502ff01bb0080033800fe01de0138041d0396003d036f03cc037b0000036e0474034101ff03f200e104a301a602a200c6007b037803f103590326017603b900f902e400f000a501b601fe02b0035300630384005c019303ae006c04ae01070440017703240094024e04af03490052010f00710310024c02540272006d04bc00a3008401b601df03b3]
def w0419 : IdealWitness := ⟨[[1149,820,78,545,380,554,982],[1067,510,192,443,275,347,492],[931,34,653,293,170,176,692],[44,837,590,304,1022,133,707],[736,124,300,468,375,82,1101],[519,834,1050,76,550,753,16]],[[1,1157,1176,370,576,801,412,922]],[unpackResidue 65536 32768 77 0x7de279547694752870526d9a6b76648f69bc6916632d689568ae662c6a8c6a296c436b5f6ded6f946b076aed6b0b670a673965b564da67ed693c69c36e6c70ea6e6d6e5870cd6c3f70f56d936a026efd6b136ad46df669f06af46c946b7d6dd36e436fbe72c073c96fc5751c75517585738a72656f7972af72f272106de96fed6ed86fdf6e956b09686b6acf6ca46cd970b27378729979067f3c,unpackResidue 65536 32768 77 0x7dc47c2d793b775f743672b56e796cd46b106c6769a16d546a3b6a456c1f6b476a826a7e6ab06fb56bd66c906cbc6c036dc870a06ce16c6f6cad6dba6f356d52695a6aad6ac16d3b6d406ea16f5c71876fa26f4a71206e2470716f1a6ec372347347713672947423735a72ca73d37162746b776f6fe172fc753873f674d872736d9f70b96ef26af36b7c6cad6bbb70ad7270736d75987b947f4b,unpackResidue 65536 32768 77 0x7cb6797e78bd77ca74186f4d6d626a89703f6e2b68e06bc96fc16b8e6e8a6f196abc71b87032713571b372b26ea57299712e6ee069ec6bd86cbd708b6eb96ef46b836fad6f316d196f0a6e326ef06a8c71756c2a6f166aea6ba86c036cfc6ba06fff71536fd774ce70cc738672b574896fc5750f7130723072be72b76dff70216ec46e236a6b6c9d6b726c386cf46e8f70ac76de760678f07f61,unpackResidue 65536 32768 77 0x7d157b637a6c7627739f704e69a66c2b6c77662869596b09662e6b3367c26b426d916eae700d6fa970c96f586dd96c476a3a6a4d6b856cb46c7c6e186c166fa27242710f7353712b750b6fbe6e886e5a721b707b70926f336e2671d472c07364727c75a3773776cd7266738d713b7125738a6d6371e174ee73dc741a73026fe96fd86d4969ac6dfd696c6ac76d706db774b2778178847d517ff9,unpackResidue 65536 32768 77 0x7e6d7a8679b6788d759b751673c76f5774af71d26f0571626d536e656d6269126d9c70ab6c9b703f6d606f3270826e1c6cd170d16d4f6fce6c2f6e0c6e4071036eaa6dc86dc4695c6a3c69516d7469226c5168876c356a6e6bee6c5b6eea6c506ced6e636cdc6fb76cd770a66ca06f2f72b771ed708a716172c773a87297740f6fb46e47708f705369316f1f720f734a75357757782b7cfe7f82,unpackResidue 65536 32768 77 0x7f327f8f7a3f781076ed727470fc70ce69e86d5070356feb71886cc76d026ccc6c8170be6dfb6ee670af6ebf70606b0564b167bf690d679e680c67ff687e6b7869686a436c426e2b6c766bf771c96e026e346bf06c806bc26c38647a691b6bea6af86e31717d6f36702f73a372d875286ed5716c739177f576c27556734a72f872126fa26ffb6ff06e7d6f496d7e718c7591767a79307d5f7fa8]⟩
theorem read0419 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0419=evaluate z t r0419 :=
  read_mul_of_packed (f:=c0002) (k:=c0418) (a:=r0002) (b:=r0418) (c:=r0419) (stride:=77) (base:=2^40) (w:=w0419) h (read0002 z t h) (read0418 z t h) (by decide)

def r0420 : Tensor := [unpackResidue 65536 0 70 0x2a003f1032d004502cb022203330007001f02cd017f00bc02b1012b03da0299037a03030026016e02d200ba0192002b03c9045a03f2040d012a03a903ac043103fd03a70279037001e7030401fe01d203b501c10290047c041a00ca02a2034a0353046101b50342002c01bf009b03960434003d0185000502de048c0399019c04b103c5034c00e0032b0173,unpackResidue 65536 0 70 0x1f03ef045801fa01f9045203c6036e04b403da02fb02120077025a03980111043300f00380049e0370027302b2027301d5000e00c900aa01ac02100113036c022c038700fb02a904100305015f0307049a00d604af02450197002d0371009703ff009d01dd00ae0186028603510293026b020002c300b003d40410042a00e4033700fe031903d2037b032d,unpackResidue 65536 0 70 0x146034600bb021a002702e7028402fe02c303e9011e01660381049f00350032018c030d020503d103d301d1024a03dd029f044e01b8028a004300860347044000dd0437025b02a200840445013c026e03dc02c30316032b02bb049800c2009300a5023803ff005c023b049502720101007f0360041d038e0384030503b00105026f01dd0281014b0012004a,unpackResidue 65536 0 70 0x2a101bb023602ae03a9000001ee0092035c005101ca01ae035f000a02c6002f037b026401c4022901d90286002c012d00bd00480347023503f803fc0402041302ad012103e6033f03ae038d0090029b0167032601bd02490357043c049200b7009800d70181030f03e3028602df0086012e039a0278015704830063044b02c401a102cb0409011b01b00041,unpackResidue 65536 0 70 0x295017800e701b500f90149023a014504520161025200d803a2014c011c000202a6023a03f0022003bf034a03df03b602b7047a017102ef032f015a026101070045031701ff0441039b02e401a9048b00c602470290001b005d0255041f005b02e30250022a03ee015002a6044d0311020300c001d100d500c700f002ce03b6031e03640254016d027f0469,unpackResidue 65536 0 70 0x1cb027502ff01bb0080033800fe01de0138041d0396003d036f03cc037b0000036e0474034101ff03f200e104a301a602a200c6007b037803f103590326017603b900f902e400f000a501b601fe02b0035300630384005c019303ae006c04ae01070440017703240094024e04af03490052010f00710310024c02540272006d04bc00a3008401b601df03b3]
theorem read0420 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0420=evaluate z t r0420 :=
  read_add_of (f:=c0390) (k:=c0419) (a:=r0390) (b:=r0419) (c:=r0420) h (read0390 z t h) (read0419 z t h) (by decide)

def r0421 : Tensor := [[224,1082]]
theorem read0421 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0421=evaluate z t r0421 :=
  read_reduced (f:=c0421) (b:=r0421) h (by decide)

def r0422 : Tensor := [[653,1065,558]]
theorem read0422 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0422=evaluate z t r0422 :=
  read_reduced (f:=c0422) (b:=r0422) h (by decide)

def r0423 : Tensor := [[448,17,752,1116]]
theorem read0423 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0423=evaluate z t r0423 :=
  read_reduced (f:=c0423) (b:=r0423) h (by decide)

def r0424 : Tensor := [[1101,803,837,97]]
theorem read0424 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0424=evaluate z t r0424 :=
  read_reduced (f:=c0424) (b:=r0424) h (by decide)

def r0425 : Tensor := [[],[1101,803,837,97]]
theorem read0425 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0425=evaluate z t r0425 :=
  read_mul_of (f:=c0002) (k:=c0424) (a:=r0002) (b:=r0424) (c:=r0425) h (read0002 z t h) (read0424 z t h) (by decide)

def r0426 : Tensor := [[448,17,752,1116],[1101,803,837,97]]
theorem read0426 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0426=evaluate z t r0426 :=
  read_add_of (f:=c0423) (k:=c0425) (a:=r0423) (b:=r0425) (c:=r0426) h (read0423 z t h) (read0425 z t h) (by decide)

def r0427 : Tensor := [[],[448,17,752,1116],[1101,803,837,97]]
theorem read0427 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0427=evaluate z t r0427 :=
  read_mul_of (f:=c0002) (k:=c0426) (a:=r0002) (b:=r0426) (c:=r0427) h (read0002 z t h) (read0426 z t h) (by decide)

def r0428 : Tensor := [[653,1065,558],[448,17,752,1116],[1101,803,837,97]]
theorem read0428 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0428=evaluate z t r0428 :=
  read_add_of (f:=c0422) (k:=c0427) (a:=r0422) (b:=r0427) (c:=r0428) h (read0422 z t h) (read0427 z t h) (by decide)

def r0429 : Tensor := [[],[653,1065,558],[448,17,752,1116],[1101,803,837,97]]
theorem read0429 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0429=evaluate z t r0429 :=
  read_mul_of (f:=c0002) (k:=c0428) (a:=r0002) (b:=r0428) (c:=r0429) h (read0002 z t h) (read0428 z t h) (by decide)

def r0430 : Tensor := [[224,1082],[653,1065,558],[448,17,752,1116],[1101,803,837,97]]
theorem read0430 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0430=evaluate z t r0430 :=
  read_add_of (f:=c0421) (k:=c0429) (a:=r0421) (b:=r0429) (c:=r0430) h (read0421 z t h) (read0429 z t h) (by decide)

def r0431 : Tensor := [[187,649,291,1019]]
theorem read0431 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0431=evaluate z t r0431 :=
  read_reduced (f:=c0431) (b:=r0431) h (by decide)

def r0432 : Tensor := [[93,826,631,218,922]]
theorem read0432 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0432=evaluate z t r0432 :=
  read_reduced (f:=c0432) (b:=r0432) h (by decide)

def r0433 : Tensor := [[280,353,103,73,291]]
theorem read0433 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0433=evaluate z t r0433 :=
  read_reduced (f:=c0433) (b:=r0433) h (by decide)

def r0434 : Tensor := [[],[280,353,103,73,291]]
theorem read0434 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0434=evaluate z t r0434 :=
  read_mul_of (f:=c0002) (k:=c0433) (a:=r0002) (b:=r0433) (c:=r0434) h (read0002 z t h) (read0433 z t h) (by decide)

def r0435 : Tensor := [[93,826,631,218,922],[280,353,103,73,291]]
theorem read0435 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0435=evaluate z t r0435 :=
  read_add_of (f:=c0432) (k:=c0434) (a:=r0432) (b:=r0434) (c:=r0435) h (read0432 z t h) (read0434 z t h) (by decide)

def r0436 : Tensor := [[],[93,826,631,218,922],[280,353,103,73,291]]
theorem read0436 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0436=evaluate z t r0436 :=
  read_mul_of (f:=c0002) (k:=c0435) (a:=r0002) (b:=r0435) (c:=r0436) h (read0002 z t h) (read0435 z t h) (by decide)

def r0437 : Tensor := [[187,649,291,1019],[93,826,631,218,922],[280,353,103,73,291]]
theorem read0437 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0437=evaluate z t r0437 :=
  read_add_of (f:=c0431) (k:=c0436) (a:=r0431) (b:=r0436) (c:=r0437) h (read0431 z t h) (read0436 z t h) (by decide)

def r0438 : Tensor := [[],[187,649,291,1019],[93,826,631,218,922],[280,353,103,73,291]]
theorem read0438 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0438=evaluate z t r0438 :=
  read_mul_of (f:=c0002) (k:=c0437) (a:=r0002) (b:=r0437) (c:=r0438) h (read0002 z t h) (read0437 z t h) (by decide)

def r0439 : Tensor := [[653,1065,558],[187,649,291,1019],[93,826,631,218,922],[280,353,103,73,291]]
theorem read0439 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0439=evaluate z t r0439 :=
  read_add_of (f:=c0422) (k:=c0438) (a:=r0422) (b:=r0438) (c:=r0439) h (read0422 z t h) (read0438 z t h) (by decide)

def r0440 : Tensor := [[896,592,127,947,994,922]]
theorem read0440 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0440=evaluate z t r0440 :=
  read_reduced (f:=c0440) (b:=r0440) h (by decide)

def r0441 : Tensor := [[989,860,267,1067,49,291]]
theorem read0441 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0441=evaluate z t r0441 :=
  read_reduced (f:=c0441) (b:=r0441) h (by decide)

def r0442 : Tensor := [[],[989,860,267,1067,49,291]]
theorem read0442 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0442=evaluate z t r0442 :=
  read_mul_of (f:=c0002) (k:=c0441) (a:=r0002) (b:=r0441) (c:=r0442) h (read0002 z t h) (read0441 z t h) (by decide)

def r0443 : Tensor := [[896,592,127,947,994,922],[989,860,267,1067,49,291]]
theorem read0443 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0443=evaluate z t r0443 :=
  read_add_of (f:=c0440) (k:=c0442) (a:=r0440) (b:=r0442) (c:=r0443) h (read0440 z t h) (read0442 z t h) (by decide)

def r0444 : Tensor := [[],[896,592,127,947,994,922],[989,860,267,1067,49,291]]
theorem read0444 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0444=evaluate z t r0444 :=
  read_mul_of (f:=c0002) (k:=c0443) (a:=r0002) (b:=r0443) (c:=r0444) h (read0002 z t h) (read0443 z t h) (by decide)

def r0445 : Tensor := [[93,826,631,218,922],[896,592,127,947,994,922],[989,860,267,1067,49,291]]
theorem read0445 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0445=evaluate z t r0445 :=
  read_add_of (f:=c0432) (k:=c0444) (a:=r0432) (b:=r0444) (c:=r0445) h (read0432 z t h) (read0444 z t h) (by decide)

def r0446 : Tensor := [[],[93,826,631,218,922],[896,592,127,947,994,922],[989,860,267,1067,49,291]]
theorem read0446 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0446=evaluate z t r0446 :=
  read_mul_of (f:=c0002) (k:=c0445) (a:=r0002) (b:=r0445) (c:=r0446) h (read0002 z t h) (read0445 z t h) (by decide)

def r0447 : Tensor := [[448,17,752,1116],[93,826,631,218,922],[896,592,127,947,994,922],[989,860,267,1067,49,291]]
theorem read0447 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0447=evaluate z t r0447 :=
  read_add_of (f:=c0423) (k:=c0446) (a:=r0423) (b:=r0446) (c:=r0447) h (read0423 z t h) (read0446 z t h) (by decide)

def r0448 : Tensor := [[56,746,1031,728,121,922]]
theorem read0448 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0448=evaluate z t r0448 :=
  read_reduced (f:=c0448) (b:=r0448) h (by decide)

def r0449 : Tensor := [[],[56,746,1031,728,121,922]]
theorem read0449 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0449=evaluate z t r0449 :=
  read_mul_of (f:=c0002) (k:=c0448) (a:=r0002) (b:=r0448) (c:=r0449) h (read0002 z t h) (read0448 z t h) (by decide)

def r0450 : Tensor := [[989,860,267,1067,49,291],[56,746,1031,728,121,922]]
theorem read0450 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0450=evaluate z t r0450 :=
  read_add_of (f:=c0441) (k:=c0449) (a:=r0441) (b:=r0449) (c:=r0450) h (read0441 z t h) (read0449 z t h) (by decide)

def r0451 : Tensor := [[],[989,860,267,1067,49,291],[56,746,1031,728,121,922]]
theorem read0451 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0451=evaluate z t r0451 :=
  read_mul_of (f:=c0002) (k:=c0450) (a:=r0002) (b:=r0450) (c:=r0451) h (read0002 z t h) (read0450 z t h) (by decide)

def r0452 : Tensor := [[280,353,103,73,291],[989,860,267,1067,49,291],[56,746,1031,728,121,922]]
theorem read0452 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0452=evaluate z t r0452 :=
  read_add_of (f:=c0433) (k:=c0451) (a:=r0433) (b:=r0451) (c:=r0452) h (read0433 z t h) (read0451 z t h) (by decide)

def r0453 : Tensor := [[],[280,353,103,73,291],[989,860,267,1067,49,291],[56,746,1031,728,121,922]]
theorem read0453 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0453=evaluate z t r0453 :=
  read_mul_of (f:=c0002) (k:=c0452) (a:=r0002) (b:=r0452) (c:=r0453) h (read0002 z t h) (read0452 z t h) (by decide)

def r0454 : Tensor := [[1101,803,837,97],[280,353,103,73,291],[989,860,267,1067,49,291],[56,746,1031,728,121,922]]
theorem read0454 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0454=evaluate z t r0454 :=
  read_add_of (f:=c0424) (k:=c0453) (a:=r0424) (b:=r0453) (c:=r0454) h (read0424 z t h) (read0453 z t h) (by decide)

def r0455 : Tensor := [[],[1101,803,837,97],[280,353,103,73,291],[989,860,267,1067,49,291],[56,746,1031,728,121,922]]
theorem read0455 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0455=evaluate z t r0455 :=
  read_mul_of (f:=c0002) (k:=c0454) (a:=r0002) (b:=r0454) (c:=r0455) h (read0002 z t h) (read0454 z t h) (by decide)

def r0456 : Tensor := [[448,17,752,1116],[1194,416,255,315,922],[1176,945,230,1020,72,922],[765,507,534,921,98,582],[56,746,1031,728,121,922]]
theorem read0456 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0456=evaluate z t r0456 :=
  read_add_of (f:=c0447) (k:=c0455) (a:=r0447) (b:=r0455) (c:=r0456) h (read0447 z t h) (read0455 z t h) (by decide)

def r0457 : Tensor := [[],[448,17,752,1116],[1194,416,255,315,922],[1176,945,230,1020,72,922],[765,507,534,921,98,582],[56,746,1031,728,121,922]]
theorem read0457 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0457=evaluate z t r0457 :=
  read_mul_of (f:=c0002) (k:=c0456) (a:=r0002) (b:=r0456) (c:=r0457) h (read0002 z t h) (read0456 z t h) (by decide)

def r0458 : Tensor := [[653,1065,558],[635,666,1043,922],[74,29,886,533,631],[243,85,333,1093,363,922],[765,507,534,921,98,582],[56,746,1031,728,121,922]]
theorem read0458 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0458=evaluate z t r0458 :=
  read_add_of (f:=c0439) (k:=c0457) (a:=r0439) (b:=r0457) (c:=r0458) h (read0439 z t h) (read0457 z t h) (by decide)

def r0459 : Tensor := [unpackResidue 65536 0 70 0x34f01a7040a0254036e041901ae018e0033017a027f04540435040902670057029b011202b5001d01f60294047e048a00a003500318043703ee014d03830429034a01dc03bf0209031402e301fc02f202a3024b048f049503cb03f604bb00e000ad007c00aa000f021f042803a700dc024d044a0152026c0430022801e1048a01e6036503ea04b1000b0312,unpackResidue 65536 0 70 0x1ea003d0495046e000c020601f904bb025304b503de0384043e0198038a00e30468017f04200027036d015a022602db03a300be01fa013c030d048d03bc040e022c04780410009301c1012a041f01bf00b2026d0181043a00ad006e038902b700df013501d30097045b0402039b049e01b4008b01940069040601cd02780243028900710178044d00ed0161,unpackResidue 65536 0 70 0x2910020029c03c7045102f501d7029700bc049704a00170023401f301f803e600d202e001e302f8020d022402780227010204b9031a021e00130268019801b5034901750349022f026b03f50113028e01b300e902e900d9008200be003e015602e9015b021b00900259045a038400e503a603d503a40315045b00c7033101bb0353034202f1044100bc04a5,unpackResidue 65536 0 70 0xd1003c0225038302ac01b1021203640314012f006c03ab022e011500e902be028a015801e9038a00c2021d02910103013a018004b7017c025403cf02d9021504860151041c033d033102ee01d1011d007f036504b5005004b802c803d004ad020a044e01cb0325045201420187040301eb02a60307012701590357012303f7008b037e0065009202c6027c,unpackResidue 65536 0 70 0x13701b003cb045101f9028a01a302bb0088015a0298043600fa041501df0145041002ae01be01720080004801ca003a0172000301df00a900b90403034b02730304024300fc010002c2008b02a601be047003b6016f02850048005f002e00780277038903d4040902d0005b0196004b01c2034e048e00aa01ad03e202490125047a03300110016c04a101a7,unpackResidue 65536 0 70 0x3f303590041047000d203ae0436039a01d70499022c02c400250375007704b8021e015000cf033e0238004500b502cb02920053014103b903d103290398038103b002ec022d012b030e031a030600a902c8030b0165046e024203250185004e03e4008f02020059033501c4028500da03a7026e0324016002370473044e0192043f03b40236031b042a009b]
def w0459 : IdealWitness := ⟨[[834,816,549,323,982],[696,733,229,839,492],[631,868,1095,868,692],[218,1154,716,840,707],[1168,1006,1079,1183,1101],[403,722,521,769,16]],[[56,746,1031,728,121,922]],[unpackResidue 65536 32768 75 0x7de279ff785675366dfb6c6871766be76de770536f446d376e336f536e3d6fb87461750b74aa747371846faa6d6a6a456b696dbb6e436f5b7227736773e675d4734873e276076f41737871977291725d72ec70ee70f36f1d706871de70c073f275bf76d7761979a075f57935758f78187504780e762e7605754b74767389768073d770a76ffe72a66d6b6d9d716672e8750a7ad17f52,unpackResidue 65536 32768 75 0x7dc47ce17887762b719170ef6fa171436eec74676f0d6fcc6f51701b6e826f04724572f671c7735771ce708370d17129700b727772997378744371566f816f1f6f7970d9706573a772be764a73b775ad727e72dc72a0717272437434758f75d1765b7659770177a3772a72ba787676e9759f7839779b794f78a4752c7398758a71f9707f71366f796df570627168746e77937ca87f84,unpackResidue 65536 32768 75 0x7cb67a87781872c46c376c766ee86b7d6cd16f096eb66e966ee06b806bbf6fda6e75731175a37628732773206e8a6d5a6b0a6c3c6d7371866f1a6e056e3872f06fd16f226fc96f7f6f2c6ecc73a7702f71796d556d1b6af269c76d446eb371db746c762673a275d273ba72e471ab769675087663773d76bd724d71cc707e71396c7f6d6f6ae56cf5693868ee6e9071e875307aaf7f64,unpackResidue 65536 32768 75 0x7d157c4e7927745b6ef371586e496d276d716f4f6b8a6de56c3c6d316f6970a472db73a2755f7370739f6f6b70166eb96e246ecf6f896fbb6e8e706073f6754e75607456772072da710c7405710f752773047354715c73db7141720d74037584790379b179f276ef754c725d74ab6ee3762d77807933783b7664762d72e47226712b6ecb6d816e4b6c856cc2727d74d377b77d1f7fc2,unpackResidue 65536 32768 75 0x7e6d7b047760742e6eb06c396e316e366f466d976ce46d1d698b678b68e26a386c6b6f0a6eee72c1716b6e6d6b1c6a1167a86b1669cf6d546cfa6fa76c336d936bca6aed6c196ba76bc36a056cb669036d576a476b6669d5696368056c8a6d5b6dad70d1723671386d4c709c6f4470c77162750e76ba74cc76e974956e516eef6ede6a8f67d46b7f671769ab6ba670af74967aea7f34,unpackResidue 65536 32768 75 0x7f327fd07a4778a47601731f71a474e1743f798d754873e374b2718873b372a1750a771175e07650778371e870596f106fae70956fa86f5d725771eb6f7a7155734b731f72137480758374d675277390742d7443719e6f9e70ad6f6570dc731d7537760277ea77897795757374e975ca76f67d1779c2786f7813791775df76927787744d74d073d273bd748a765278a37abd7de67fb8]⟩
theorem read0459 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0459=evaluate z t r0459 :=
  read_mul_of_packed (f:=c0002) (k:=c0458) (a:=r0002) (b:=r0458) (c:=r0459) (stride:=75) (base:=2^32) (w:=w0459) h (read0002 z t h) (read0458 z t h) (by decide)

def r0460 : Tensor := [unpackResidue 65536 0 70 0x34f01a7040a0254036e041901ae018e0033017a027f04540435040902670057029b011202b5001d01f60294047e048a00a003500318043703ee014d03830429034a01dc03bf0209031402e301fc02f202a3024b048f049503cb03f604bb00e000ad007c00aa000f021f042803a700dc024d044a0152026c0430022801e1048a01e6036503ea04b1044503f2,unpackResidue 65536 0 70 0x1ea003d0495046e000c020601f904bb025304b503de0384043e0198038a00e30468017f04200027036d015a022602db03a300be01fa013c030d048d03bc040e022c04780410009301c1012a041f01bf00b2026d0181043a00ad006e038902b700df013501d30097045b0402039b049e01b4008b01940069040601cd0278024302890071017801be005903ee,unpackResidue 65536 0 70 0x2910020029c03c7045102f501d7029700bc049704a00170023401f301f803e600d202e001e302f8020d022402780227010204b9031a021e00130268019801b5034901750349022f026b03f50113028e01b300e902e900d9008200be003e015602e9015b021b00900259045a038400e503a603d503a40315045b00c7033101bb035303420290027400cd01a8,unpackResidue 65536 0 70 0xd1003c0225038302ac01b1021203640314012f006c03ab022e011500e902be028a015801e9038a00c2021d02910103013a018004b7017c025403cf02d9021504860151041c033d033102ee01d1011d007f036504b5005004b802c803d004ad020a044e01cb0325045201420187040301eb02a60307012701590357012303f7008b037e00c603d7012c020c,unpackResidue 65536 0 70 0x13701b003cb045101f9028a01a302bb0088015a0298043600fa041501df0145041002ae01be01720080004801ca003a0172000301df00a900b90403034b02730304024300fc010002c2008b02a601be047003b6016f02850048005f002e00780277038903d4040902d0005b0196004b01c2034e048e00aa01ad03e202490125047a03300110016c04a101a7,unpackResidue 65536 0 70 0x3f303590041047000d203ae0436039a01d70499022c02c400250375007704b8021e015000cf033e0238004500b502cb02920053014103b903d103290398038103b002ec022d012b030e031a030600a902c8030b0165046e024203250185004e03e4008f02020059033501c4028500da03a7026e0324016002370473044e0192043f03b40236031b042a009b]
theorem read0460 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0460=evaluate z t r0460 :=
  read_add_of (f:=c0430) (k:=c0459) (a:=r0430) (b:=r0459) (c:=r0460) h (read0430 z t h) (read0459 z t h) (by decide)

def r0461 : Tensor := [[128,541]]
theorem read0461 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0461=evaluate z t r0461 :=
  read_reduced (f:=c0461) (b:=r0461) h (by decide)

def r0462 : Tensor := [[893,1139,951]]
theorem read0462 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0462=evaluate z t r0462 :=
  read_reduced (f:=c0462) (b:=r0462) h (by decide)

def r0463 : Tensor := [[256,615,786,279]]
theorem read0463 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0463=evaluate z t r0463 :=
  read_reduced (f:=c0463) (b:=r0463) h (by decide)

def r0464 : Tensor := [[1149,1008,820,934]]
theorem read0464 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0464=evaluate z t r0464 :=
  read_reduced (f:=c0464) (b:=r0464) h (by decide)

def r0465 : Tensor := [[],[1149,1008,820,934]]
theorem read0465 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0465=evaluate z t r0465 :=
  read_mul_of (f:=c0002) (k:=c0464) (a:=r0002) (b:=r0464) (c:=r0465) h (read0002 z t h) (read0464 z t h) (by decide)

def r0466 : Tensor := [[256,615,786,279],[1149,1008,820,934]]
theorem read0466 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0466=evaluate z t r0466 :=
  read_add_of (f:=c0463) (k:=c0465) (a:=r0463) (b:=r0465) (c:=r0466) h (read0463 z t h) (read0465 z t h) (by decide)

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.WholeDag
