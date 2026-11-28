module

public import RKCert.ReviewedNative.ScaledIntegerFlagReplay
import Mathlib.Tactic.Ring

@[expose] public section

-- BEGIN GENERATED LITERAL DATA
namespace RKResearch.Certified.DIRK12FactorialBooleEighteenFlag
open RKResearch ScaledIntegerFlagReplay FiniteRootedTree
open scoped Matrix
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false

def rows : Array (Array ℤ) := #[#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[69040766824444800000, 69040766824444800000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[-46027177882963200000, 368217423063705600000, -46027177882963200000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[69040766824444800000, 138081533648889600000, 138081533648889600000, 69040766824444800000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 315614934054604800000, -78903733513651200000, 315614934054604800000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[42958699357432320000, 196382625633976320000, 73643484612741120000, 196382625633976320000, 42958699357432320000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[2356591507607715840000, -8689931184303452160000, 10641483526541091840000, -5744191799793807360000, -16238388357109416960000, 17398273239760089600000, -276163067297779200000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[-10356115023666720000, 331395680757335040000, 41424460094666880000, -47342240108190720000, -36246402582833520000, 466025176065002400000, 739722501690480000, 82848920189333760000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[120985724720931840000, 0, 112218643219415040000, 512999511860183040000, 147286969225482240000, -315614934054604800000, -1001952171601920000, 448874572877660160000, 78903733513651200000, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[-439586945911990800000, 1411500121744204800000, -180821055968784000000, -1834824914246016000000, -623284700498460000000, 2860260339869856000000, 6340478585918400000, -424107567635875200000, 536298813725598000000, 69040766824444800000, 0, 0, 0, 0, 0, 0, 0, 0], #[-11616638700388785970854035568480000, 74828205510591741240570544849920000, -4393851802352315369659048874880000, -73534897889747542575991755463680000, -26227767934889843168146010005680000, 87717768575336581342285227002400000, 289771686328787663704223242800000, -13978334044153191805554929174400000, 2273527763391903513105136680000000, -105330691348661020536538675200000, -35252452472768581794567048086400000, 0, 0, 0, 0, 0, 0, 0], #[-91346444240846422194514292009135625, 588405190056138954249640791778800000, -34550677611475907151132593313660000, -578235376263989114297778134990160000, -206239808521037623438497682726194375, 689761166096194879282061051123133750, 2278594856094000133881677591345625, -109917433457012936999197273981815000, 17877690993500605402830913553960625, -828258876968255092913438190690000, -277204643030604183482204738771265000, 6417832424666604480000, 0, 0, 0, 0, 0, 0], #[27715187823000483358420550393800320, -178526493219996729439347401092915200, 10482931518266858496383892780518400, 175440896383503302725860224920166400, 62574685607568107482575414260774400, -209278647135556985330731847889031680, -691342557819336000322671144556800, 33349763514068624295772328931609600, -5424223874768799271175149728992640, 251299878523111427316160446996480, 84105942063212352045474153094625280, -1058830992479417794560, 345203834122224000000, 0, 0, 0, 0, 0], #[970312229546856160256592972174916875, -6250235097657086533016356369420080000, 367008757748172608576635353192120000, 6142207962318136591362016164178320000, 2190747654060086147628493845827960625, -7326871894049734172654103270927656250, -24203990351514107664801508854684375, 1167579436836482411594829641938350000, -189902763607480447788862087477246875, 8798040517418123686410486067200000, 2944559664638723119539621461529600000, -58865908974321556800000, 0, 207122300473334400000, 0, 0, 0, 0], #[-671148468759250795089808621300455360000, 4323181330134222544330185253406008320000, -253853716652580174860150570850180480000, -4248460797650525473882249219176545280000, -1515302898065087956469232654469067280000, 5067872693703084689101841571866193120000, 16741488530829585973071161079262800000, -807594841460000896046502869010715200000, 131352512240139488133012386931728160000, -6085455012872117309302392964043520000, -2036701847008000166111644069900969920000, 40528975542992502128640000, 745326460036620000000000, 0, -138081533648889600000, 0, 0, 0], #[21019532205194706805189841624883840000, -135396642363866617850259260119833600000, 7950381504187451546013346265063040000, 133056488564761648389103340154455040000, 47457395120615808472572783411912240000, -158719446226332136723936833585079200000, -524322521344977082498755078660720000, 25292862263695152605284988489482560000, -4113796707856669049079507396295200000, 190588854151455487036404147360000000, 63786959306795378261107329981278400000, -1122934619572538572800000, -79168647908196000000000, 0, 0, 966570735542227200000, 0, 0], #[-6966494841848074719501962962897120000, 44874453028898212004163958245196800000, -2634991644864401108894411917196160000, -44098856825735985072205853225180160000, -15728784783973881300312497973990960000, 52604320240935682295972417553995040000, 173775995809832416164784788028080000, -8382802850962568269597176249869440000, 1363433936870030714731937606416320000, -63166784893134157735320228925440000, -21140885470236139305996339536288640000, 421762053792758497280000, 6260053541280000000000, 0, 0, 0, 46027177882963200000, 0], #[107815474327940078258429839547695226880, -694489919012709535148213842780490956800, 40779887230326315515984808077459865600, 682486569490569967464654724625881497600, 243423189219841052631819783236956569600, -814119563314107908493101363154756280320, -2689407204107967778540758920715571200, 129734663714238592675309646554096406400, -21100895063529112803485720620223631360, 977587298868590952106943345610424320, 327182413312676541574358054247709949760, -6509307438334364362997760, -109676189583975168000000, 4998667243565623541760, -2386837938787948800, 16707865571515641600, 778295936768631462720, 0]]

def weights : Array ℤ := #[11297580025818240000, 0, 0, 0, 0, 73012298217763322880, 0, 392736608814183480000, 73012298217763322880, 83924880191792640000, 191036275388664086304, 272654576921761284096, 83924880191792640000, 272654576921761284096, 195286740446286720, 195286740446286720, 191036275388664086304, 11297580025818240000]

def clocks : Array ℤ := #[0, 138081533648889600000, 276163067297779200000, 414244600946668800000, 552326134595558400000, 552326134595558400000, -552326134595558400000, 828489201893337600000, 1104652269191116800000, 1380815336488896000000, 92054355765926400000, 414244600946668800000, 276163067297779200000, 1242733802840006400000, 1933141471084454400000, -276163067297779200000, 1564924048020748800000, 1656978403786675200000]

def sizes : Array Nat := #[0, 0, 0, 1, 2, 3, 5, 8, 12, 14, 15, 16]

def pivots : Array (Array Nat) := #[#[], #[], #[], #[1], #[1, 2], #[1, 2, 3], #[1, 2, 3, 4, 6], #[1, 2, 3, 4, 5, 6, 7, 8], #[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13], #[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], #[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], #[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]]

def basisRows : Array (Array (Array ℤ)) := #[#[], #[], #[], #[#[0, 7, -56, 21, -32, 0, -224, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], #[#[0, 7, 0, -21, 64, 0, -1344, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 28, -21, 48, 0, -560, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], #[#[0, 7, 0, 0, -32, 0, -4704, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 7, 0, -12, 0, -980, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 7, -32, 0, -1120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], #[#[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], #[#[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 18217312210944, 0, 0, 0, 62622010725120, -12739824690761302314006987776, -100178521151202771871880206305, 30394905380394526597187536128, 1064129480011708825206882500649, -736040265518418188554857173469696, 23051862271228985357461992368640, -7640069152814960927088787962880, 118239903754883446376900394897408], #[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 768542858899200, 0, 1707873019776000, 492030416690627505068566496000, 3869039072509519561754428144125, -1173895114148074504074742672896, -41098216354785036337538380627125, 28426937366472102543950708681376000, -890296191205276159563310616544000, 295070497440267835802831847136000, -4566595736294881927391465908568064], #[0, 0, 0, 0, 0, 0, 0, 0, 7286924884377600, -34157460395520000, 1336782470806845890358341888000, 10511674554155726867686978162725, -3189319923986805162540135840768, -111658493745210834982394054537625, 77232281341089547094410152920448000, -2418818637746190698770410107366400, 801668058010366369421388107929600, -12406845033278953284171105572954112]], #[#[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 4862521125, 0, 0, 0, 0, 0, 0, -3034213182, 0, -1794270295125, 131885121375, -10640135000, 199769833197], #[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 52515228150, 0, 0, 0, 0, -15209966079, 0, -288239201105625, -6601277158875, -1613674452500, 30670341278544], #[0, 0, 0, 0, 0, 0, 0, 0, 1320684750, 0, 0, 0, -111417768, 0, -562027764375, 4729843125, -4119445000, 71583544098], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 34037647875, 0, 0, -350101521, 0, -4827157335000, 4179357000, -57445960000, 804499952256], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 114133250, 0, -116700507, 0, -202369288275, -41447969325, -902085250, 18405337104], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 919016492625, -159335092224, 0, -5339083559040000, -328752079488000, -25973623808000, 516177412337664], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43762690125, -55133563161600, -716020300800, -434779136000, 7261127774208]], #[#[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 14587563375, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1714078308600, -30106252000, 444436018587], #[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 1050304563, 0, 0, 0, 0, 0, 0, 0, -362098801575, -11659892750, 166910304726], #[0, 0, 0, 0, 0, 0, 0, 0, 19255583655, 0, 0, 0, 0, 0, 0, -514223492580, -33116877200, 444436018587], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 116700507, 0, 0, 0, 0, 0, -716461200, -138424000, 1486145232], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 831875, 0, 0, 0, 0, -527012325, -2828375, 42869574], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1750507605, 0, 0, 0, -981970698240, -12648120320, 188600721408], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 350101521, 0, 0, -75228426000, -692120000, 10403016624], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 656440351875, 0, -34368974438400, -3478233088000, 43566766645248], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 361675125, -10333575, 1331000, -28579716]], #[#[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 1085025375, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4976240000, 77133523887], #[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 52081218, 0, 0, 0, 0, 0, 0, 0, 0, -963627500, 14483952063], #[0, 0, 0, 0, 0, 0, 0, 0, 2387055825, 0, 0, 0, 0, 0, 0, 0, -5473864000, 77133523887], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 8680203, 0, 0, 0, 0, 0, 0, -11440000, 128963016], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13750, 0, 0, 0, 0, 0, -233750, 3720087], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 217005075, 0, 0, 0, 0, -4181196800, 65464713216], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8680203, 0, 0, 0, -57200000, 902741112], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16275380625, 0, 0, -104529920000, 1374758977536], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2170050750, 0, 6655000, -150043509], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 62001450, -1331000, 21434787]], #[#[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 9625, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -62203], #[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 1008, 0, 0, 0, 0, 0, 0, 0, 0, 0, -35041], #[0, 0, 0, 0, 0, 0, 0, 0, 9625, 0, 0, 0, 0, 0, 0, 0, 0, -62203], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, -52], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 220000, 0, 0, 0, 0, 0, 0, -3720087], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 39375, 0, 0, 0, 0, 0, -950272], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, -52], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 39375, 0, 0, 0, -950272], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7000, 0, 0, -121], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7000, 0, -121], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 220000, -3720087]]]

def scales : Array ℤ := #[1, 1, 1, 7, 28, 7, 1, 196746971878195200, 20218362837750, 7220843870625, 358058373750, 13860000]

def coeffs : Array (Array ℤ) := #[#[], #[], #[], #[1], #[4, 1], #[1, 1, 1], #[1, 1, 1, 1, 1], #[196746971878195200, 196746971878195200, 196746971878195200, 196746971878195200, 10800, 196746971878195200, 256, 27], #[20218362837750, 20218362837750, 20218362837750, 20218362837750, 4158, 20218362837750, 385, 15309, 594, 177147, 22, 462], #[7220843870625, 7220843870625, 7220843870625, 7220843870625, 495, 7220843870625, 6875, 375, 61875, 8680203, 4125, 20625, 11, 19965], #[358058373750, 358058373750, 358058373750, 358058373750, 330, 358058373750, 6875, 150, 41250, 26040609, 1650, 41250, 22, 165, 5775], #[13860000, 13860000, 13860000, 13860000, 1440, 13860000, 13750, 1440, 1980000, 63, 352, 1980000, 352, 1980, 1980, 63]]

def D : ℤ := 1656978403786675200000

def packet : Packet 18 where
  a i j := (rows.getD i.val #[]).getD j.val 0
  w i := weights.getD i.val 0
  clock i := clocks.getD i.val 0
  stageScale := D
  weightScale := D
  size k := sizes.getD k 0
  pivot k i := ⟨((pivots.getD k #[]).getD i.val 0)%18, Nat.mod_lt _ (by decide)⟩
  basis k i j := ((basisRows.getD k #[]).getD i.val #[]).getD j.val 0
  spanScale k := scales.getD k 1
  liftCoeff k i := (coeffs.getD k #[]).getD i.val 0

def blockA (d : Nat) : Bool := (List.finRange (packet.size d)).all (checkA packet d)
def blockC (d : Nat) : Bool := (List.finRange (packet.size d)).all (checkC packet d)
def blockS (d : Nat) : Bool := (List.finRange (packet.size d)).all (checkSilent packet d)
def blockP (d e : Nat) : Bool :=
  (List.finRange (packet.size d)).all fun i =>
    (List.finRange (packet.size e)).all (checkProduct packet d e i)

end RKResearch.Certified.DIRK12FactorialBooleEighteenFlag
-- END GENERATED LITERAL DATA

namespace RKResearch.Certified.DIRK12FactorialBooleEighteenFlag
open RKResearch ScaledIntegerFlagReplay FiniteRootedTree
open scoped Matrix
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false

theorem check_D_pos : D ≠ 0 := by decide +kernel
theorem node_checked : checkNode packet=true := by decide +kernel

private theorem scales_checked :
    (List.range 12).all (fun k => decide (packet.spanScale k≠0))=true := by
  decide +kernel

theorem scale_nonzero (k : Nat) (h : k<12) : packet.spanScale k≠0 :=
  of_decide_eq_true (List.all_eq_true.mp scales_checked k (List.mem_range.mpr h))

private theorem s_checked : (List.range 12).all blockS=true := by decide +kernel
private theorem prim_checked : (List.range 11).all (checkPrimitive packet)=true := by decide +kernel
private theorem scalar_checked : (List.range 12).all (checkScalar packet)=true := by decide +kernel

theorem silent_checked (k : Nat) (h : k<12) (i : Fin (packet.size k)) :
    checkSilent packet k i=true :=
  List.all_eq_true.mp (List.all_eq_true.mp s_checked k (List.mem_range.mpr h))
    i (List.mem_finRange i)

theorem primitive_checked (k : Nat) (h : k+1<12) :
    checkPrimitive packet k=true :=
  List.all_eq_true.mp prim_checked k (List.mem_range.mpr (by omega))

theorem scalar_receipt (k : Nat) (h : k<12) :
    checkScalar packet k=true :=
  List.all_eq_true.mp scalar_checked k (List.mem_range.mpr h)

theorem raw_bush_checked :
    (139676866560:ℤ)*((13:ℤ)*output packet (packet.clock^12)-D^13)=496733*D^13 := by
  decide +kernel

theorem raw_mixed_checked :
    (27935373312:ℤ)*((130:ℤ)*output packet (packet.clock^2 * act packet (packet.clock^9))-
      D^13)=(-485825)*D^13 := by
  decide +kernel

theorem two_prime_products : (-208128:ℤ)*496733+(-212801)*(-485825)=1 := by decide +kernel

theorem D_paid : D.toNat ∣ (Nat.factorial 12)^7 := by decide +kernel
theorem D_cast : (Int.ofNat D.toNat) = D := by decide +kernel

end RKResearch.Certified.DIRK12FactorialBooleEighteenFlag

namespace RKResearch.Certified.DIRK12FactorialBooleEighteenFlag
open RKResearch ScaledIntegerFlagReplay FiniteRootedTree
open scoped Matrix
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false

theorem actA0 : blockA 0=true := by decide +kernel
theorem actC0 : blockC 0=true := by decide +kernel
theorem actA1 : blockA 1=true := by decide +kernel
theorem actC1 : blockC 1=true := by decide +kernel
theorem actA2 : blockA 2=true := by decide +kernel
theorem actC2 : blockC 2=true := by decide +kernel
theorem actA3 : blockA 3=true := by decide +kernel
theorem actC3 : blockC 3=true := by decide +kernel
theorem actA4 : blockA 4=true := by decide +kernel
theorem actC4 : blockC 4=true := by decide +kernel
theorem actA5 : blockA 5=true := by decide +kernel
theorem actC5 : blockC 5=true := by decide +kernel

end RKResearch.Certified.DIRK12FactorialBooleEighteenFlag

namespace RKResearch.Certified.DIRK12FactorialBooleEighteenFlag
open RKResearch ScaledIntegerFlagReplay FiniteRootedTree
open scoped Matrix
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false

theorem actA6 : blockA 6=true := by decide +kernel
theorem actC6 : blockC 6=true := by decide +kernel
theorem actA7 : blockA 7=true := by decide +kernel
theorem actC7 : blockC 7=true := by decide +kernel
theorem actA8 : blockA 8=true := by decide +kernel
theorem actC8 : blockC 8=true := by decide +kernel
theorem actA9 : blockA 9=true := by decide +kernel
theorem actC9 : blockC 9=true := by decide +kernel
theorem actA10 : blockA 10=true := by decide +kernel
theorem actC10 : blockC 10=true := by decide +kernel

end RKResearch.Certified.DIRK12FactorialBooleEighteenFlag

namespace RKResearch.Certified.DIRK12FactorialBooleEighteenFlag
open ScaledIntegerFlagReplay
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem check0 : (List.range 12).all (fun e => if 0≤e then blockP 0 e else true)=true := by decide +kernel

private theorem check1 : (List.range 11).all (fun e => if 1≤e then blockP 1 e else true)=true := by decide +kernel

private theorem check2 : (List.range 10).all (fun e => if 2≤e then blockP 2 e else true)=true := by decide +kernel

private theorem check3 : (List.range 9).all (fun e => if 3≤e then blockP 3 e else true)=true := by decide +kernel

private theorem check4 : (List.range 8).all (fun e => if 4≤e then blockP 4 e else true)=true := by decide +kernel

private theorem check5 : (List.range 7).all (fun e => if 5≤e then blockP 5 e else true)=true := by decide +kernel


private theorem checked (d : Nat) (h : d<6) :
    (List.range (12-d)).all (fun e => if d≤e then blockP d e else true)=true := by
  rcases (show d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5

private theorem ordered_products (d e : Nat) (h : d+e<12) (hle : d≤e)
    (i : Fin (packet.size d)) (j : Fin (packet.size e)) :
    checkProduct packet d e i j=true := by
  have h0 := checked d (by omega)
  have h1 := List.all_eq_true.mp h0 e (List.mem_range.mpr (by omega))
  rw [if_pos hle] at h1
  exact List.all_eq_true.mp (List.all_eq_true.mp h1 i (List.mem_finRange i))
    j (List.mem_finRange j)

theorem product_receipt (d e : Nat) (h : d+e<12)
    (i : Fin (packet.size d)) (j : Fin (packet.size e)) :
    checkProduct packet d e i j=true := by
  by_cases le : d≤e
  · exact ordered_products d e h le i j
  · have h1 := ordered_products e d (by omega) (by omega) j i
    unfold checkProduct at h1 ⊢
    rw [Nat.add_comm d e,mul_comm]
    exact h1

end RKResearch.Certified.DIRK12FactorialBooleEighteenFlag

/-! The literal width-18 DIRK12 by integer structural flags and one
integer Bézout identity for the thirteenth bush and one mixed defect. -/
namespace RKResearch.Certified.DIRK12FactorialBooleEighteenFlag

open RKResearch ScaledIntegerFlagReplay FiniteRootedTree
open scoped Matrix
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false


private theorem actionA (k : Nat) (hk : k+1<12) (i : Fin (packet.size k)) :
    checkA packet k i=true := by
  have h : blockA k=true := by
    rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact actA0
    · exact actA1
    · exact actA2
    · exact actA3
    · exact actA4
    · exact actA5
    · exact actA6
    · exact actA7
    · exact actA8
    · exact actA9
    · exact actA10
  exact List.all_eq_true.mp h i (List.mem_finRange i)

private theorem actionC (k : Nat) (hk : k+1<12) (i : Fin (packet.size k)) :
    checkC packet k i=true := by
  have h : blockC k=true := by
    rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact actC0
    · exact actC1
    · exact actC2
    · exact actC3
    · exact actC4
    · exact actC5
    · exact actC6
    · exact actC7
    · exact actC8
    · exact actC9
    · exact actC10
  exact List.all_eq_true.mp h i (List.mem_finRange i)

theorem receipts : Receipts 12 packet where
  stage_ne := check_D_pos
  weight_ne := check_D_pos
  scale_ne := scale_nonzero
  node := node_checked
  stepA := actionA
  stepC := actionC
  product := product_receipt
  primitive := primitive_checked
  silent := silent_checked
  scalar := scalar_receipt

theorem rational_order12 : HasOrder 12 (A packet) (b packet) := order receipts

def bush13 : FiniteRootedTree := bushyTree 13
def mixed13 : FiniteRootedTree := .butcherProduct (bushyTree 3) (bushyTree 10)

def integerDefect (t : FiniteRootedTree) : ℤ :=
  (t.factorial:ℤ)*(packet.w ⬝ᵥ Φ t (matrix packet))-D^13

theorem integer_bush_scaled :
    (139676866560:ℤ)*integerDefect bush13=496733*D^13 := by
  unfold integerDefect bush13
  rw [Φ_bushyTree]
  change (139676866560:ℤ)*((13:ℤ)*(packet.w ⬝ᵥ ((matrix packet) *ᵥ (1:VI 18))^12)-
    D^13)=496733*D^13
  rw [←act_eq,eq_of_eqV node_checked,←output_eq]
  exact raw_bush_checked

theorem integer_mixed_scaled :
    (27935373312:ℤ)*integerDefect mixed13=(-485825)*D^13 := by
  unfold integerDefect mixed13
  rw [Φ,Φ_bushyTree,Φ_bushyTree]
  change (27935373312:ℤ)*((130:ℤ)*(packet.w ⬝ᵥ
    (((matrix packet) *ᵥ (1:VI 18))^2 *
      ((matrix packet) *ᵥ ((matrix packet) *ᵥ (1:VI 18))^9)))-D^13)=(-485825)*D^13
  rw [←act_eq packet (1:VI 18),eq_of_eqV node_checked,
    ←act_eq packet (packet.clock^9),←output_eq]
  exact raw_mixed_checked

section Target

variable {R : Type*} [CommRing R]

def targetA (u : R) : Matrix (Fin 18) (Fin 18) R :=
  normalizedA packet u

def targetB (u : R) : Fin 18→R := normalizedB packet u

theorem target_order12 (u : R) (hu : (D:R)*u=1) :
    HasOrder 12 (targetA u) (targetB u) := transport receipts u u hu hu

private theorem cast_defect_zero (u : R) (hu : (D:R)*u=1) (t : FiniteRootedTree)
    (ht : (t.order:Nat)-1=12)
    (paid : (t.factorial:R)*(targetB u ⬝ᵥ Φ t (targetA u))=1) :
    (Int.castRingHom R) (integerDefect t)=0 := by
  let f := Int.castRingHom R
  have hA : (matrix packet).map f = f D • targetA u := by
    change _ = f D • (u • (matrix packet).map f)
    rw [smul_smul,show f D*u=1 from hu,one_smul]
  have hb : f ∘ packet.w = f D • targetB u := by
    change _ = f D • (u • (f∘packet.w))
    rw [smul_smul,show f D*u=1 from hu,one_smul]
  change f ((t.factorial:ℤ)*(packet.w ⬝ᵥ Φ t (matrix packet))-D^13)=0
  simp only [map_sub,map_mul,map_natCast,map_pow,RingHom.map_dotProduct,map_Φ]
  change (t.factorial:R)*((f ∘ packet.w) ⬝ᵥ Φ t ((matrix packet).map f))-(f D)^13=0
  rw [hA,hb,Φ_matrix_smul,ht,smul_dotProduct,dotProduct_smul]
  simp only [smul_eq_mul]
  calc
    _ = (f D)^13*((t.factorial:R)*(targetB u ⬝ᵥ Φ t (targetA u))-1) := by ring
    _ = 0 := by rw [paid,sub_self,mul_zero]

theorem target_not_order13 [Nontrivial R] (u : R) (hu : (D:R)*u=1) :
    ¬ HasOrder 13 (targetA u) (targetB u) := by
  intro h
  let f := Int.castRingHom R
  have hB : f (integerDefect bush13)=0 :=
    cast_defect_zero u hu bush13 (by decide +kernel) (h bush13 (by decide +kernel))
  have hM : f (integerDefect mixed13)=0 :=
    cast_defect_zero u hu mixed13 (by decide +kernel) (h mixed13 (by decide +kernel))
  have b0 := congrArg f integer_bush_scaled
  have m0 := congrArg f integer_mixed_scaled
  simp only [map_mul,map_pow,hB,mul_zero] at b0
  simp only [map_mul,map_pow,hM,mul_zero] at m0
  have hD : IsUnit (f D) := IsUnit.of_mul_eq_one _ hu
  obtain ⟨v,hv⟩ := (hD.pow 13).exists_right_inv
  have clear (z : R) (he : 0=z*(f D)^13) : z=0 := by
    have q := congrArg (fun s : R => s*v) he
    change (0:R)*v=(z*(f D)^13)*v at q
    rw [zero_mul,mul_assoc,hv,mul_one] at q
    exact q.symm
  have bb : f 496733=0 := clear _ b0
  have mm : f (-485825)=0 := clear _ m0
  have e := congrArg f two_prime_products
  rw [map_add,map_mul,map_mul,map_one,bb,mm,mul_zero,mul_zero,zero_add] at e
  exact zero_ne_one e

theorem first_diag (u : R) : targetA u 0 0=0 := by
  change u*(matrix packet 0 0:R)=0
  rw [show matrix packet 0 0=0 by decide +kernel,Int.cast_zero,mul_zero]

theorem second_diag (u : R) (hu : (D:R)*u=1) : (24:R)*targetA u 1 1=1 := by
  have e := congrArg (Int.castRingHom R)
    (show (24:ℤ)*matrix packet 1 1=D by decide +kernel)
  simp only [map_mul,Int.coe_castRingHom,Int.cast_ofNat] at e
  change (24:R)*(u*(matrix packet 1 1:R))=1
  calc
    _ = ((24:R)*(matrix packet 1 1:R))*u := by ring
    _ = _ := by rw [e]; exact hu

/-- One genuine lower triangular width-18 tableau over every admissible
nonzero commutative coefficient ring, with exact rooted order twelve. -/
theorem exists_exact_factorial [Nontrivial R] (h : IsUnit (Nat.factorial 12:R)) :
    ∃ (U : Matrix (Fin 18) (Fin 18) R) (w : Fin 18→R),
      U.IsLowerTriangular ∧ U 0 0=0 ∧ (24:R)*U 1 1=1 ∧
      HasOrder 12 U w ∧ ¬ HasOrder 13 U w := by
  have he : IsUnit (D.toNat:R) :=
    isUnit_of_dvd_unit (Nat.cast_dvd_cast (α:=R) D_paid)
      (by simpa only [Nat.cast_pow] using h.pow 7)
  have hD : IsUnit (D:R) := by
    rw [←D_cast]
    change IsUnit (((D.toNat:ℤ):R))
    simpa only [Int.cast_natCast] using he
  obtain ⟨u,hu⟩ := hD.exists_right_inv
  exact ⟨targetA u,targetB u,normalized_lower packet u,first_diag u,second_diag u hu,
    target_order12 u hu,target_not_order13 u hu⟩

end Target
end RKResearch.Certified.DIRK12FactorialBooleEighteenFlag

#print axioms RKResearch.Certified.DIRK12FactorialBooleEighteenFlag.rational_order12
#print axioms RKResearch.Certified.DIRK12FactorialBooleEighteenFlag.target_not_order13
#print axioms RKResearch.Certified.DIRK12FactorialBooleEighteenFlag.exists_exact_factorial
