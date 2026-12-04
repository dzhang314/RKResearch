module

public import RKCert.ReviewedNative.SDIRK8NegativeWholeDagPart000

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.WholeDag
open RKResearch.Certified.IntegerPolyRootReplay
open BivariateResidue
open RKResearch.Certified.Graded.NativePencilProjection
open Dag
set_option maxRecDepth 4096

def r0042 : Tensor := [unpackResidue 65536 0 70 0x1f000a02a70392032a03280165017e014b016e01c001170140026c02bc03a6010d0195036d043e00e40002047903ce01ca00b303c8033f00b504bb019b02bf0461008502e2025e0290048c0267030d02f7010c0285019403b901ee0192023d021000b203b002710096041e000201f8001d019103f3036300120433040101e803c8003d04ba01ba02aa001f,unpackResidue 65536 0 70 0x3f2015c0408032a04b700ec018402c8019502920219013503bf0396025902cc03f502b6014f010a0285039a02b3010003ef046e035603d60038021602b3024502c702d6005400ad02b30402046b02120417025f00c902ea012d04ae03b9002700410336030b00d0003a022b04b7044e0146036a003b032501720294032c01a9008c04a90418015c022f03b5,unpackResidue 65536 0 70 0x11f02580131035c0300019e0147034d01780071039e0436016c00e7009f026f03b5029c022f03f1009f002e00c4007b01e303ef03e201ee024d03e9020900c903e803e4003804a6015c038703ea04630046003a03cd044d047400b302e20043031c0363046900f3045f00d502d903d50259020f013c000103ba0430007500b401ea03b603a00297038c02b5,unpackResidue 65536 0 70 0x2110261019f0255030f01c200de0431002c03e50322045a02ee0347001f0156049c02f701aa049c007703a600f50368024b047c00a70011025200a60403046e017301f0011b03860421011501c102fc049a00be0099018f012e0234021b038e00e5015801dc0345023004a30147035d030f008a01000021026003f9006900c4000f029a00a401c402b00227,unpackResidue 65536 0 70 0x16e00a7004d01ff023c00be016a04b1011600f1016f017300eb047f00880122013e02c9047700a7034603ad033800b003580149009602ff00f000e1019103b8019703a9027103ed0273037902e403a3038a01100394012a0075025d030900c802d10464029200ca00be024500630041017b011502a4038d0224013a02a503f6027a0040030700a402d6036f,unpackResidue 65536 0 70 0x31603a801d90216045d00f7013e02a50189012000c30289032701ce004e00970286039f0311023100d3011a01130362041d0192020001820213027703bb0359039000d401d0049a01d10362026e015e0000038b0376041902c302ac01fd0079008f043801a40482047b023804440493002202b200f8024502b302770408008602b901c7034802b401f102b3]
def w0042 : IdealWitness := ⟨[unpackResidue 65536 0 69 0x37b02120403045704b50085035c02ed037c00bc01360334014f0034047f0468041d009b044800ec014e001a04a4002c021e000a00a103330275023504750384019a03680111037d0156023001610082011e00c5013f0007047b00a500eb02f401a4024c04040196037500d803a9033b010b019401ca007502da0313024f03d0038400890151013f049a,unpackResidue 65536 0 69 0x6b036403c70497042f0035028a0050043403c60242040b01b802190049001e0222017d0379018f02eb041901fc01490469021801a603bf00dd042c011c017901330441048d015302e102d50049012501f3028902f5006a032000a604ab0086035e004d03f6027403d700d5041d015701ba044000cb01de00fa049b00b2041803ae03d602d8038c0360,unpackResidue 65536 0 69 0x49f02d501d70197019202cf03e304300228002f03b2037c002b043f026000d403150331039100eb002c02a0044a043903bc01ea0280003902b5009903ae01e500a200b8006a027603360309023802ed00be016101ce0069046c025d044803b100ef009f0231041001c2032a01b103e6000103bb0446048901a401c40250001b02ae019a01d703d702b8,unpackResidue 65536 0 69 0x31f02c9029b043e042a008d017e013b03c0024c0249018303aa035f01a60219026e00e40356015d007601c903ee013601f102dd00c701d9018301bb02fa040f02560296040601a3046402060201000f023600ee01b5032401710230014401ce001e011a02120071043000fe019803f0028e0476002d022804a8018b00a4020401a801bf0144048d00a9,unpackResidue 65536 0 69 0x414006e04030067036e008c026903c1032a02d9004f04230358029c04420362033904aa024600c8047a024503680181022c0070028001540098038c029d003e024e04b3032601a301e504890139035300d202a903090037039002f20046048703c50390029402f2022002080040047902cf022b04ad02f203f5015903ff03d100b7048c03650389020f,unpackResidue 65536 0 69 0x3350233002200950252034c04b302270341015d001f030904b603ce014a011101bc03fa0057005b030803b2016b03a20493036a022103730360011400b1010401cb045b04b600b90496008d002801e701a702150420034304b4005b02370231007701a404340414046002b0040f027b037203fe00e2040e0330031602490063025f02cd03cc042300fd,unpackResidue 65536 0 69 0x171031204ad0137030e030e018403290219026901bc02150364041601b300fe02480027033300a0006d04b1028103970207048b0445008204710474039c02a2015e01be0148037f03ec02d401a503b7028902bb001200a1044200fc043f00d60356017303dd009e022503ee04ba02d601010214046204ac02cd0144001b04a302750229012003d103bd,[77,943]],[unpackResidue 65536 0 70 0x10003fd023f0324041303e1026c0498038d00a800a7000203da03530094031c026a03c8045c004100cf034a004203f20144009f00ab0279035801ed0400038900e2007003c0031101fb02870175034002d100730095027e029d042e01ca0153036c02cd001f0226006600a601db00e1011b02700493027004a004a4041c012600d400e202b50145033a010e,unpackResidue 65536 0 70 0x1eb02a800ce03a001d200eb023500c8041e01cd02a20259028e03ed048a020302ac001503ba000b022d013803f8024c039c042c023102d801b801ae01a5000f020b0342006b048d01f303750100031902dd01e703cf0096019202eb014001d3047403ac00eb038500a40075017703800379032a027f03c801fe0383033b00c3018801b901ac033602740460],[unpackResidue 16777216 8388608 139 0x7fff697ffa607ff7427ff2ec7fed677fe6707fe5d27fe0af7fdce17fda2b7fdbb67fd96f7fd23d7fd1037fd2747fce4a7fcad47fcb337fc70e7fc5787fc3457fc1b67fbcd37fb5787fb5697fafc97fb2847fb2a27fab5f7fafd17fb07f7fae847fa6c77facef7fa5307f9eec7f9a1f7f9bbf7f97c47f926b7f94877f94367f92bf7f91617f92f17f8e9a7f926d7f88fd7f8b2d7f90ff7f85377f84867f8c7b7f85887f86b77f7d837f82077f841a7f7ce97f73927f83207f79097f74c37f6fa27f6fb17f70097f65f67f6c0e7f61227f5bc77f58117f6dac7f62c97f6c227f6f977f75ff7f7d4a7f79d37f84f47f82617f7dc97f82a97f8a4e7f849a7f8df87f8fca7f93b27f98997f9f8a7f9f377fa1c67f9c427fa2a37fa5677fa7097fa8537fa0917fa8a57fb0767fad997fb1a57fb3dc7fb85e7fb90d7fbe237fbf8e7fc4567fc6567fc9537fd0147fcfdf7fce357fcc3d7fce127fcd717fd1547fcda97fd6227fd4617fd8fe7fd77e7fe14d7fdd3b7fdd207fde777fe0357fdecf7fe1327fe2337fe1f67fe5577fec7d7fee087ff1ce7ff30e7ff69b7ff69a7ff91a7ffe9f,unpackResidue 16777216 8388608 139 0x7ffe417ff9a57ff5a37fefff7fe8d77fe19a7fe2357fdb5e7fd5b27fd4f97fd0cd7fc9aa7fc5537fbbce7fbde67fb4c27fb50b7fba447faef37fb03a7faaeb7fa5277f9f757f94337f970d7f8fb27f97417f923f7f8d567f85da7f80217f7ad87f7c0f7f71a17f709e7f6e427f6f117f6ee57f66f37f64f77f698b7f5f457f65417f54377f53867f4d2d7f48497f46d17f4c987f49ca7f4c5a7f49927f47807f41047f46af7f3c3f7f38d47f37957f39697f34ce7f29327f27c47f1e667f2b557f1fe77f1e137f0c977f19f27f01357f06f17efbca7f0d347f107d7f1fbd7f1ada7f254f7f1e127f24e37f33757f2ec07f371d7f3e027f4c5c7f45377f4fe47f4a7e7f51447f513c7f56917f4bf07f62627f5cbd7f64567f68e57f665e7f762b7f73eb7f7f407f715d7f88f37f83eb7f87c37f85c97f92487f90847f98307f9b9c7f95647fa1e97fa5217fac037fa8f97fafcf7facdc7fb53a7fb1197fb43b7fbd057fbde97fbf577fc5577fc8607fc8837fc5b97fca327fc6027fc9157fce4e7fd43a7fd2cb7fd6e77fdfbc7fe2467fe5877fe8b87fecc87ff0037ff6117ffcd5,unpackResidue 16777216 8388608 139 0x7ffde57ff5d07ff2f37feec47fe8ee7fe3917fe2677fdb717fd5c47fd3d37fd1ee7fcb7f7fc30b7fc3fd7fbc627fbbf37fb9667fb1a47fa9d17fb3867fa9ae7fa8287fa2a87f9e167f9c537f97ea7f8f227f8f5d7f80c57f86547f83b97f821f7f7ef97f79e57f752d7f70577f773b7f6b837f6c027f648a7f5d467f5ebd7f5ba17f52be7f4f2a7f4cfa7f52527f4f447f47647f43117f40027f40747f42ee7f42ad7f385a7f40897f35d37f335e7f2ef87f271e7f2af67f205a7f1bc07f1b327f1bad7f08277f0fe97f04f47f07c87efa797f0a0e7f029f7f0d577f10547f15ea7f1e3b7f21807f23d07f25f97f27947f31af7f33f47f36e77f40cf7f492b7f46187f45d77f43bb7f44bc7f54327f4de77f5a817f5fea7f6c697f63317f6d937f6f4b7f71fd7f77b57f75157f7b427f7d1c7f87af7f85777f902d7f89cc7f96d47f962a7f98e47f99647fa0947fa6d27fa5677fada17fad637faf347fb3ad7fb6127fb9307fb7537fbafe7fc5017fbe687fbf217fc5787fc8db7fc5177fcb117fd28a7fd7d57fdb117fe30c7fe58f7fe7267feb207fee297ff1827ff5667ffe27,unpackResidue 16777216 8388608 139 0x7ffd707ff61a7ff53f7ff12b7fe8097fe2707fe4497fda487fd54c7fd5377fcf797fca9e7fc5fb7fbbff7fbacc7fbaab7fb7147fb7787fb4a67fb3837fb0ef7fac0b7fa2a77f9f2f7f9c0a7f97797f942b7f94a77f94737f8d3e7f8e0c7f8c6a7f874d7f870e7f7bdd7f7aa77f75537f70177f6ef07f6cd87f619c7f65977f65c27f5f8c7f5e067f56597f56d37f59027f56a27f56737f54f47f54487f4f487f49237f46bd7f3d3e7f3d717f405a7f414b7f36787f39907f30d07f27f07f32a57f1ec37f1cb17f186d7f17897f0db17f09527f0dcf7f1ff97f14a67f22647f27047f2d647f33227f315a7f33a17f3d017f3f487f3b927f42a17f46dc7f52f17f5b187f54ac7f55a87f64cf7f60877f64cd7f68287f6b627f6b107f70177f70147f71fd7f79427f7af37f76457f7d087f83d37f85017f91e17f903c7f99487f9beb7fa4167f9f867fa21c7faa347fa45a7fb10a7fad507fb5577fb7337fbcea7fb7717fbce97fba657fbf4d7fbe8c7fc56c7fc2c27fc7307fc5b67fc8d97fd2837fd3c37fd84f7fdfd77fe1667fe8d47fe8067fed1e7fef567ff4127ff89d7ffba5,unpackResidue 16777216 8388608 139 0x7ffe027ff8087ff8287ff1777fee827fec2a7feae87fe3217fe2477fdb087fd80e7fd4fe7fcdf27fc9687fbfb17fc2ca7fb7bc7fb7da7fad6b7faf867fae5e7fa9107f9f687fa5df7f9cf97f97447f99df7f8fae7f919c7f924f7f87c77f89377f87a77f80707f82337f78177f717e7f6b667f72347f62527f67ef7f5dbe7f64c47f57447f594a7f5a3f7f4a887f56c37f4bf37f42d97f4b6c7f435f7f368d7f45e47f38387f3b087f3a607f327e7f2c5f7f29357f25597f1cbe7f29577f1bcd7f21977f18107f0e817f09187f0f717f01ea7f02037f15897f0da07f0db97f1a207f10947f17187f1bea7f243e7f2a377f26167f2ed07f34b27f3b337f3ab87f441b7f46677f54017f4e107f58567f54427f58487f5d677f5f877f64fc7f6ec37f73c97f6c9d7f75d67f71657f766c7f7f4a7f79887f7ff97f8f9a7f8f297f91537f925c7f95097f9fba7f9a127f9c687fa7467fa4d67fa8377fb21b7fb42c7fb02c7fbeca7fbc6c7fb9d17fbf427fc3917fc8317fc1dd7fca397fcac97fccfe7fd11c7fd5f77fdb047fde347fe41a7fe9177fe97e7fef8a7ff4447ff93d7ffda1,unpackResidue 16777216 8388608 139 0x7ffef07ffac17ff8e07ff4957ff0fc7feea37fee067fe76f7fe5f57fdf027fd9547fdc027fd8097fd2f07fcee37fc5397fc4287fc7307fbd197fc00f7fb7d37fb8447fb5427fabe37fa71e7f9e4e7f97f37f97d67f94af7f97567f925e7f82d77f89107f839b7f7c427f7ab37f72887f6f697f6eb47f6d477f6c777f69cd7f62597f5e307f59057f51bc7f499e7f436c7f3ec47f44727f47ce7f47f97f3cb97f38de7f381e7f31287f2f267f25997f22887f2ed57f23847f21f47f20f47f10917f0ee37f19af7f13337f11927f0cdc7f01e77f07a87f07bc7f108f7f125d7f15de7f1a377f1ad07f1bca7f27cb7f1b337f28da7f2d217f362f7f3e137f3a237f3a9e7f371b7f3fff7f43ec7f48057f49067f4da77f52827f58507f595d7f637f7f671b7f6c0e7f74d77f74b97f76127f77cc7f7d137f7a867f839b7f8a4e7f96727f94687f93af7f9dc37f9c267f9f027fa8de7faaa37faf027fba897fb4847fb6c57fb6be7fba597fbfb87fc3b87fc9ce7fc96d7fcb467fd0067fd30a7fd7c67fd9f57fdf257fe27d7fe53c7fe9cb7fec0a7fef697ff0e77ff66f7ff9be7fff53,unpackResidue 16777216 8388608 139 0x7fff927ffe607ffb4c7ff59b7ff5297ff10c7fee697fefb87fec5f7fea077fe8747fe1e07fe0ec7fdf7b7fd8127fdac57fd34a7fd7b67fd69a7fd5397fd4627fd0807fc9047fc78e7fc14c7fbea67fb8267fb6c37fb41a7fb4de7fad957fab927fa7367fa1807fa6107f9cd67fa0e37f9a637f9b7e7f99827f935d7f92777f8ff17f88fd7f8a6d7f83827f878c7f88237f7bbb7f7fcc7f7df97f75647f7e6d7f72df7f796c7f762e7f77c97f70e87f6f1e7f68db7f6bcf7f6d4b7f69a27f65467f5cb87f5d2c7f58ca7f58a47f54e67f54277f50bb7f5c467f53327f60de7f60c17f68557f64337f67477f67677f6aa37f6c9b7f6ef07f78b47f7b977f85f67f7af57f82097f74a97f7eab7f82517f829c7f7f4c7f8b967f8fd47f906f7f98007f956c7f9edf7f9a377fa5177f9ee27fa8807faab37fb0c87faf5c7fb3317fb6d57fb49d7fbb367fc22c7fc2607fc31c7fc66a7fc9567fccd07fce017fd3317fd2ac7fd2247fd1ab7fd3987fd87e7fdb727fdbc57fdd557fdddc7fe1de7fe0607fe56b7fe6e37fecea7fec987febb27fef9b7ff2e67ff6bd7ff7b67ffae37fff0c,unpackResidue 65536 32768 72 0x80017d6d7dcf7d8a7c2c7cbf7eb97c837eb67dbb7c597df37c727d737d347ea87f157f667e5b7e247cd27cd87c8f7ca77dd67ea37d5e7e027ca67d9f7e4e7edb7da77d3e7fb07cd07f1f7cbb7f527dc57dd17c5a7df77cac7c697f2e7f157eb57eb47f977dec7fb77c547f057f997f3f7fe67fe97ec87e387eef7d6e7d147e507c787c987c1f7d987c6a7c8d7f1d7ff2]⟩
theorem read0042 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0042=evaluate z t r0042 :=
  read_mul_of_packed (f:=c0041) (k:=c0029) (a:=r0041) (b:=r0029) (c:=r0042) (stride:=139) (base:=2^40) (w:=w0042) h (read0041 z t h) (read0029 z t h) (by decide)

def r0043 : Tensor := [[1193]]
theorem read0043 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0043=evaluate z t r0043 :=
  read_reduced (f:=c0043) (b:=r0043) h (by decide)

def r0044 : Tensor := [[0,1193]]
theorem read0044 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0044=evaluate z t r0044 :=
  read_mul_of (f:=c0043) (k:=c0037) (a:=r0043) (b:=r0037) (c:=r0044) h (read0043 z t h) (read0037 z t h) (by decide)

def r0045 : Tensor := [[90]]
theorem read0045 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0045=evaluate z t r0045 :=
  read_reduced (f:=c0045) (b:=r0045) h (by decide)

theorem read0046 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0046=evaluate z t r0037 :=
  read_mul_of (f:=c0001) (k:=c0037) (a:=r0001) (b:=r0037) (c:=r0037) h (read0001 z t h) (read0037 z t h) (by decide)

theorem read0047 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0047=evaluate z t r0037 :=
  read_add_of (f:=c0046) (k:=c0008) (a:=r0037) (b:=r0008) (c:=r0037) h (read0046 z t h) (read0008 z t h) (by decide)

def r0048 : Tensor := [[0,0,1]]
theorem read0048 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0048=evaluate z t r0048 :=
  read_mul_of (f:=c0047) (k:=c0037) (a:=r0037) (b:=r0037) (c:=r0048) h (read0047 z t h) (read0037 z t h) (by decide)

theorem read0049 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0049=evaluate z t r0048 :=
  read_mul_of (f:=c0046) (k:=c0037) (a:=r0037) (b:=r0037) (c:=r0048) h (read0046 z t h) (read0037 z t h) (by decide)

theorem read0050 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0050=evaluate z t r0048 :=
  read_add_of (f:=c0049) (k:=c0008) (a:=r0048) (b:=r0008) (c:=r0048) h (read0049 z t h) (read0008 z t h) (by decide)

def r0051 : Tensor := [[0,0,2]]
theorem read0051 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0051=evaluate z t r0051 :=
  read_add_of (f:=c0048) (k:=c0050) (a:=r0048) (b:=r0048) (c:=r0051) h (read0048 z t h) (read0050 z t h) (by decide)

def r0052 : Tensor := [[0,0,180]]
theorem read0052 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0052=evaluate z t r0052 :=
  read_mul_of (f:=c0045) (k:=c0051) (a:=r0045) (b:=r0051) (c:=r0052) h (read0045 z t h) (read0051 z t h) (by decide)

def r0053 : Tensor := [[0,1193,180]]
theorem read0053 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0053=evaluate z t r0053 :=
  read_add_of (f:=c0044) (k:=c0052) (a:=r0044) (b:=r0052) (c:=r0053) h (read0044 z t h) (read0052 z t h) (by decide)

def r0054 : Tensor := [[1073]]
theorem read0054 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0054=evaluate z t r0054 :=
  read_reduced (f:=c0054) (b:=r0054) h (by decide)

theorem read0055 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0055=evaluate z t r0048 :=
  read_add_of (f:=c0048) (k:=c0008) (a:=r0048) (b:=r0008) (c:=r0048) h (read0048 z t h) (read0008 z t h) (by decide)

def r0056 : Tensor := [[0,0,0,1]]
theorem read0056 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0056=evaluate z t r0056 :=
  read_mul_of (f:=c0055) (k:=c0037) (a:=r0048) (b:=r0037) (c:=r0056) h (read0055 z t h) (read0037 z t h) (by decide)

def r0057 : Tensor := [[0,0,0,2]]
theorem read0057 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0057=evaluate z t r0057 :=
  read_mul_of (f:=c0051) (k:=c0037) (a:=r0051) (b:=r0037) (c:=r0057) h (read0051 z t h) (read0037 z t h) (by decide)

theorem read0058 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0058=evaluate z t r0057 :=
  read_add_of (f:=c0057) (k:=c0008) (a:=r0057) (b:=r0008) (c:=r0057) h (read0057 z t h) (read0008 z t h) (by decide)

def r0059 : Tensor := [[0,0,0,3]]
theorem read0059 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0059=evaluate z t r0059 :=
  read_add_of (f:=c0056) (k:=c0058) (a:=r0056) (b:=r0057) (c:=r0059) h (read0056 z t h) (read0058 z t h) (by decide)

def r0060 : Tensor := [[0,0,0,793]]
theorem read0060 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0060=evaluate z t r0060 :=
  read_mul_of (f:=c0054) (k:=c0059) (a:=r0054) (b:=r0059) (c:=r0060) h (read0054 z t h) (read0059 z t h) (by decide)

def r0061 : Tensor := [[0,1193,180,793]]
theorem read0061 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0061=evaluate z t r0061 :=
  read_add_of (f:=c0053) (k:=c0060) (a:=r0053) (b:=r0060) (c:=r0061) h (read0053 z t h) (read0060 z t h) (by decide)

def r0062 : Tensor := [[70]]
theorem read0062 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0062=evaluate z t r0062 :=
  read_reduced (f:=c0062) (b:=r0062) h (by decide)

theorem read0063 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0063=evaluate z t r0056 :=
  read_add_of (f:=c0056) (k:=c0008) (a:=r0056) (b:=r0008) (c:=r0056) h (read0056 z t h) (read0008 z t h) (by decide)

def r0064 : Tensor := [[0,0,0,0,1]]
theorem read0064 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0064=evaluate z t r0064 :=
  read_mul_of (f:=c0063) (k:=c0037) (a:=r0056) (b:=r0037) (c:=r0064) h (read0063 z t h) (read0037 z t h) (by decide)

def r0065 : Tensor := [[0,0,0,0,3]]
theorem read0065 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0065=evaluate z t r0065 :=
  read_mul_of (f:=c0059) (k:=c0037) (a:=r0059) (b:=r0037) (c:=r0065) h (read0059 z t h) (read0037 z t h) (by decide)

theorem read0066 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0066=evaluate z t r0065 :=
  read_add_of (f:=c0065) (k:=c0008) (a:=r0065) (b:=r0008) (c:=r0065) h (read0065 z t h) (read0008 z t h) (by decide)

def r0067 : Tensor := [[0,0,0,0,4]]
theorem read0067 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0067=evaluate z t r0067 :=
  read_add_of (f:=c0064) (k:=c0066) (a:=r0064) (b:=r0065) (c:=r0067) h (read0064 z t h) (read0066 z t h) (by decide)

def r0068 : Tensor := [[0,0,0,0,280]]
theorem read0068 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0068=evaluate z t r0068 :=
  read_mul_of (f:=c0062) (k:=c0067) (a:=r0062) (b:=r0067) (c:=r0068) h (read0062 z t h) (read0067 z t h) (by decide)

def r0069 : Tensor := [[0,1193,180,793,280]]
theorem read0069 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0069=evaluate z t r0069 :=
  read_add_of (f:=c0061) (k:=c0068) (a:=r0061) (b:=r0068) (c:=r0069) h (read0061 z t h) (read0068 z t h) (by decide)

def r0070 : Tensor := [[],[],[],[],[1]]
theorem read0070 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0070=evaluate z t r0070 :=
  read_mul_of (f:=c0011) (k:=c0002) (a:=r0011) (b:=r0002) (c:=r0070) h (read0011 z t h) (read0002 z t h) (by decide)

def r0071 : Tensor := [[],[],[],[],[],[1]]
theorem read0071 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0071=evaluate z t r0071 :=
  read_mul_of (f:=c0070) (k:=c0002) (a:=r0070) (b:=r0002) (c:=r0071) h (read0070 z t h) (read0002 z t h) (by decide)

def r0072 : Tensor := [[6]]
theorem read0072 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0072=evaluate z t r0072 :=
  read_reduced (f:=c0072) (b:=r0072) h (by decide)

def r0073 : Tensor := [[],[],[],[],[6]]
theorem read0073 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0073=evaluate z t r0073 :=
  read_mul_of (f:=c0072) (k:=c0070) (a:=r0072) (b:=r0070) (c:=r0073) h (read0072 z t h) (read0070 z t h) (by decide)

def r0074 : Tensor := [[],[],[],[],[1207],[1]]
theorem read0074 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0074=evaluate z t r0074 :=
  read_sub_of (f:=c0071) (k:=c0073) (a:=r0071) (b:=r0073) (c:=r0074) h (read0071 z t h) (read0073 z t h) (by decide)

def r0075 : Tensor := [[8]]
theorem read0075 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0075=evaluate z t r0075 :=
  read_reduced (f:=c0075) (b:=r0075) h (by decide)

def r0076 : Tensor := [[],[],[],[8]]
theorem read0076 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0076=evaluate z t r0076 :=
  read_mul_of (f:=c0075) (k:=c0011) (a:=r0075) (b:=r0011) (c:=r0076) h (read0075 z t h) (read0011 z t h) (by decide)

def r0077 : Tensor := [[],[],[],[8],[1207],[1]]
theorem read0077 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0077=evaluate z t r0077 :=
  read_add_of (f:=c0074) (k:=c0076) (a:=r0074) (b:=r0076) (c:=r0077) h (read0074 z t h) (read0076 z t h) (by decide)

def r0078 : Tensor := [[],[],[8]]
theorem read0078 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0078=evaluate z t r0078 :=
  read_mul_of (f:=c0075) (k:=c0006) (a:=r0075) (b:=r0006) (c:=r0078) h (read0075 z t h) (read0006 z t h) (by decide)

def r0079 : Tensor := [[],[],[8],[8],[1207],[1]]
theorem read0079 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0079=evaluate z t r0079 :=
  read_add_of (f:=c0077) (k:=c0078) (a:=r0077) (b:=r0078) (c:=r0079) h (read0077 z t h) (read0078 z t h) (by decide)

def r0080 : Tensor := [[],[1210],[8],[8],[1207],[1]]
theorem read0080 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0080=evaluate z t r0080 :=
  read_sub_of (f:=c0079) (k:=c0017) (a:=r0079) (b:=r0017) (c:=r0080) h (read0079 z t h) (read0017 z t h) (by decide)

def r0081 : Tensor := [[1211],[1210],[8],[8],[1207],[1]]
theorem read0081 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0081=evaluate z t r0081 :=
  read_sub_of (f:=c0080) (k:=c0000) (a:=r0080) (b:=r0000) (c:=r0081) h (read0080 z t h) (read0000 z t h) (by decide)

def r0082 : Tensor := [[0,40,853,840,653],[0,60,673,47,373],[0,1053,227,279,1027],[0,1053,227,279,1027],[0,120,133,94,746],[0,1193,180,793,280]]
theorem read0082 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0082=evaluate z t r0082 :=
  read_mul_of (f:=c0069) (k:=c0081) (a:=r0069) (b:=r0081) (c:=r0082) h (read0069 z t h) (read0081 z t h) (by decide)

def r0083 : Tensor := [[0,0,90]]
theorem read0083 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0083=evaluate z t r0083 :=
  read_mul_of (f:=c0045) (k:=c0049) (a:=r0045) (b:=r0048) (c:=r0083) h (read0045 z t h) (read0049 z t h) (by decide)

theorem read0084 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0084=evaluate z t r0056 :=
  read_mul_of (f:=c0049) (k:=c0037) (a:=r0048) (b:=r0037) (c:=r0056) h (read0049 z t h) (read0037 z t h) (by decide)

theorem read0085 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0085=evaluate z t r0056 :=
  read_add_of (f:=c0084) (k:=c0008) (a:=r0056) (b:=r0008) (c:=r0056) h (read0084 z t h) (read0008 z t h) (by decide)

theorem read0086 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0086=evaluate z t r0059 :=
  read_add_of (f:=c0057) (k:=c0085) (a:=r0057) (b:=r0056) (c:=r0059) h (read0057 z t h) (read0085 z t h) (by decide)

theorem read0087 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0087=evaluate z t r0060 :=
  read_mul_of (f:=c0054) (k:=c0086) (a:=r0054) (b:=r0059) (c:=r0060) h (read0054 z t h) (read0086 z t h) (by decide)

def r0088 : Tensor := [[0,0,90,793]]
theorem read0088 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0088=evaluate z t r0088 :=
  read_add_of (f:=c0083) (k:=c0087) (a:=r0083) (b:=r0060) (c:=r0088) h (read0083 z t h) (read0087 z t h) (by decide)

theorem read0089 {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t c0089=evaluate z t r0065 :=
  read_mul_of (f:=c0086) (k:=c0037) (a:=r0059) (b:=r0037) (c:=r0065) h (read0086 z t h) (read0037 z t h) (by decide)

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.WholeDag
