module

public import RKCert.ReviewedNative.ScaledIntegerFlagReplay
import Mathlib.Tactic.Ring

@[expose] public section

-- BEGIN GENERATED LITERAL DATA
namespace RKResearch.Certified.DIRK12RationalBooleSeventeenFlag
open RKResearch ScaledIntegerFlagReplay FiniteRootedTree
open scoped Matrix
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false

def rows : Array (Array ℤ) := #[#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[209973917361958458508800, 209973917361958458508800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[-139982611574638972339200, 1119860892597111778713600, -139982611574638972339200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[209973917361958458508800, 419947834723916917017600, 419947834723916917017600, 209973917361958458508800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 959880765083238667468800, -239970191270809666867200, 959880765083238667468800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[130650437469663040849920, 597259142718459615313920, 223972178519422355742720, 597259142718459615313920, 130650437469663040849920, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[7167109712621515383767040, -26428717065291837977640960, 32363979796056530404823040, -17469829924514943747932160, -49385865363532629441269760, 52913427175213531544217600, -839895669447833834035200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[-31496087604293768776320, 1007874803337400600842240, 125984350417175075105280, -143982114762485800120320, -110236306615028190717120, 1417323942193219594934400, 2249720543163840626880, 251968700834350150210560, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[367954293281908155863040, 0, 341290938696262637322240, 1560187148325772056330240, 447944357038844711485440, -959880765083238667468800, -3047240524073773547520, 1365163754785050549288960, 239970191270809666867200, 0, 0, 0, 0, 0, 0, 0, 0], #[54028444919419110054915, 787402190107344219408000, 164229599650960365762240, 188333748327715801050240, 246063184408545068565, 91746415900900375564950, 1170055550350836754605, -32058517740084728933040, 4745504270736226322325, 0, 0, 0, 0, 0, 0, 0, 0], #[-191031825875072788045440, 1605133946055860216156160, 157980375919949697354240, -424328242977272966492160, -231554569979715300077760, 361455100601657060718720, 3963793337955338247360, -74213003596713359938560, 11998509563540483343360, 796345523624612820418560, -1175853937226967367649280, 0, 0, 0, 0, 0, 0], #[-9611861584848275626473600, 41621496508192654442188800, 7175775302861850177292800, 3073903878659419066060800, -1962672866452750591339200, -29118882897017310513916800, 75288266854557100344000, 5917042771797834656179200, -29996273908851208358400, 67689369508092089735577600, -81049932101715964984396800, 419947834723916917017600, 0, 0, 0, 0, 0], #[-4805227320780528903966705, 22393718286652869599963520, 4424075448131692592759520, 4228831843849973566926720, -316683318333797503243155, -20813781731449088649717450, 35478293833599406314525, 5483693823961861528020000, -925373332793564132853375, 39685070381410148658163200, -46240193614053789284734800, 0, 629921752085875375526400, 0, 0, 0, 0], #[-91064334159794386096497792, 285490936753607121940795392, 32876506606952463654431232, -53629496049365253251739648, -34913513096939338859245248, 52430301474061591344071808, 662344595318305420297920, -25138959816642096349596672, 11506742078714802676044288, 194763362349333878365224960, -370948321368330291139986432, 730309282100830752832512, -5005600434211852014059520, 1399826115746389723392000, 0, 0, 0], #[-5716538054013656675886080, 21700142423597988583833600, 3250320225209462845440000, -641494987326733123584000, -1667587398365155018752000, 519476869202019176448000, 43636010568212347084800, -2176838957554686238894080, 4034213909411667821199360, 19070863017826880858357760, -32982196148539159411169280, 823642713683032994150400, -1967795695830827039457280, 49617030944761023744000, 139982611574638972339200, 0, 0], #[17346311201951292622821760, -82102086727041173194321920, -14230706906180342121223680, -6410312480366440272506880, 3771986525063621761216320, 100563020984792408854331520, -147835496575536587737920, -25585425226179665084958720, 15411415496174288226155520, -184406877711112737128448000, 186228548340307459893688320, 3811895609346424940820480, -9179773933865119724339200, 194354478016857430272000, -645087972368253528576000, 139982611574638972339200, 0], #[189221616275149955792655360, -866247556165950330068336640, -143389824153157878401064960, -36748084581614351213199360, 48665421938107327976663040, 878931993020923296436101120, -1620116155438156208701440, -212471005919725206582888960, 104943057851229964820213760, -1769360854770046981153751040, 1856078036439380232137809920, 8382316766918461394227200, -56482882851500751008563200, 1629134093698851003264000, 6198045616661832388224000, -2689923387949264308441600, 0]]

def weights : Array ℤ := #[231492100021277674715136, 0, 0, 0, 0, 2778289595870420729470464, 0, -503664708269528925799680, 3790329171122438688167424, -2227429241008967852752896, 1939292370808668007824384, 6308380019070911942544384, -4843027214141818052542464, -1902330028669206689280, -4132567038434006166382080, 1793515152432665319420672, -93333860756389153764864]

def clocks : Array ℤ := #[0, 419947834723916917017600, 839895669447833834035200, 1259843504171750751052800, 1679791338895667668070400, 1679791338895667668070400, -1679791338895667668070400, 2519687008343501502105600, 3359582677791335336140800, 1259843504171750751052800, 839895669447833834035200, 4199478347239169170176000, 3779530512515252253158400, -839895669447833834035200, 4479443570388447114854400, 4759408793537725059532800, 5039374016687003004211200]

def sizes : Array Nat := #[0, 0, 0, 1, 2, 3, 5, 8, 11, 13, 14, 15]

def pivots : Array (Array Nat) := #[#[], #[], #[], #[1], #[1, 2], #[1, 2, 3], #[1, 2, 3, 4, 6], #[1, 2, 3, 4, 5, 6, 7, 8], #[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], #[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], #[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], #[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]]

def basisRows : Array (Array (Array ℤ)) := #[#[], #[], #[], #[#[0, 7, -56, 21, -32, 0, -224, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], #[#[0, 7, 0, -21, 64, 0, -1344, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 28, -21, 48, 0, -560, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], #[#[0, 7, 0, 0, -32, 0, -4704, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 7, 0, -12, 0, -980, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 7, -32, 0, -1120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], #[#[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], #[#[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 100603399680, 0, 0, 0, 0, -75452549760, 628771248000, 429725849805, -5840745947136, 224299120640, -1155812080640, -10395496143360], #[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 169768236960, 0, 132631435125, 345824186400, 6382028167200, 3342312165150, 53929350643104, 3430911733760, -12673610451040, -135516793651200], #[0, 0, 0, 0, 0, 0, 0, 0, 3219308789760, 620715116385, 653922097920, 9808831468800, 9310726745775, 55265759018496, 1932762890240, -21247235609600, -185635997614080]], #[#[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 1810861194240, 0, 0, 0, 0, 0, 0, 5586436047465, 367294389083136, -6712045383680, 11470535587840, 274152130329600], #[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 12223313061120, 0, 0, 0, 0, -7878307246425, -105430925673216, 29268919214080, 67694380821760, 349863340953600], #[0, 0, 0, 0, 0, 0, 0, 0, 213042493440, 0, 0, 0, 328613885145, 2255206966272, -319744495616, -131561830400, 3183544166400], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 2808665685, 0, 0, -8425997055, -693909835776, 17110073344, 8096112640, -217678233600], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 905430597120, 0, 2148629249025, 288780621590016, -3131723571200, 3423643632640, 105889576734720], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4527152985600, 2148629249025, -15702753498624, 2420737679360, -10855875036160, -120974678323200]], #[#[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 757893915, 0, 0, 0, 0, 0, 0, 0, 0, 33628690862, 140884147600, 1240821732825], #[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 12277881423, 0, 0, 0, 0, 0, 0, -53870071138, -217220322935, -1855170186030], #[0, 0, 0, 0, 0, 0, 0, 0, 151578783, 0, 0, 0, 0, 0, 2085387161, 7688144464, 61556811030], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 12277881423, 0, 0, 0, 0, -558368911360, -2367303335936, -21060369100800], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 151578783, 0, 0, 0, 7468804582, 31960330820, 286605068418], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44581995, 0, 0, 204163778, 470428420, 3013270470], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2025850434795, 0, -18696268804096, -61542021939200, -459899688038400], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 555788871, -53727310, -235214210, -2152336050]], #[#[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 151578783, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2817682952, -49632869313], #[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 12277881423, 0, 0, 0, 0, 0, 0, 0, 31031474705, 530048624580], #[0, 0, 0, 0, 0, 0, 0, 0, 151578783, 0, 0, 0, 0, 0, 0, -1922036116, -30778405515], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 282391272729, 0, 0, 0, 0, 0, 4734606671872, 84241476403200], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1970524179, 0, 0, 0, 0, -31960330820, -573210136836], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8916399, 0, 0, 0, -94085684, -1205308188], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 405170086959, 0, 0, 4923361755136, 73583950086144], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10559988549, 0, 235214210, 4304672100], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14583127, 67204060, 645700815]], #[#[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 28237, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 840537], #[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 5134, 0, 0, 0, 0, 0, 0, 0, 0, -27705], #[0, 0, 0, 0, 0, 0, 0, 0, 2567, 0, 0, 0, 0, 0, 0, 0, 104247], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 59041, 0, 0, 0, 0, 0, 0, -1409024], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 233597, 0, 0, 0, 0, 0, 4853682], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 151, 0, 0, 0, 0, 10206], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 197659, 0, 0, 0, -10256384], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 536503, 0, 0, -10935], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14583127, 0, -645700815], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6720406, 129140163]]]

def scales : Array ℤ := #[1, 1, 1, 7, 28, 7, 1, 86921337323520, 488932522444800, 2025850434795, 2301771264014079, 38178626486]

def coeffs : Array (Array ℤ) := #[#[], #[], #[], #[1], #[4, 1], #[1, 1, 1], #[1, 1, 1, 1, 1], #[86921337323520, 86921337323520, 86921337323520, 86921337323520, 864, 86921337323520, 512, 27], #[488932522444800, 488932522444800, 488932522444800, 488932522444800, 270, 488932522444800, 40, 2295, 174080, 540, 108], #[2025850434795, 2025850434795, 2025850434795, 2025850434795, 2673, 2025850434795, 165, 13365, 165, 13365, 45441, 1, 3645], #[2301771264014079, 2301771264014079, 2301771264014079, 2301771264014079, 15185313, 2301771264014079, 187473, 15185313, 8151, 1168101, 258150321, 5681, 217971, 157837977], #[38178626486, 38178626486, 38178626486, 38178626486, 1352078, 38178626486, 7436429, 14872858, 646646, 163438, 252838586, 193154, 71162, 2618, 5681]]

def D : ℤ := 5039374016687003004211200

def packet : Packet 17 where
  a i j := (rows.getD i.val #[]).getD j.val 0
  w i := weights.getD i.val 0
  clock i := clocks.getD i.val 0
  stageScale := D
  weightScale := D
  size k := sizes.getD k 0
  pivot k i := ⟨((pivots.getD k #[]).getD i.val 0)%17, Nat.mod_lt _ (by decide)⟩
  basis k i j := ((basisRows.getD k #[]).getD i.val #[]).getD j.val 0
  spanScale k := scales.getD k 1
  liftCoeff k i := (coeffs.getD k #[]).getD i.val 0

def blockA (d : Nat) : Bool := (List.finRange (packet.size d)).all (checkA packet d)
def blockC (d : Nat) : Bool := (List.finRange (packet.size d)).all (checkC packet d)
def blockS (d : Nat) : Bool := (List.finRange (packet.size d)).all (checkSilent packet d)
def blockP (d e : Nat) : Bool :=
  (List.finRange (packet.size d)).all fun i =>
    (List.finRange (packet.size e)).all (checkProduct packet d e i)

end RKResearch.Certified.DIRK12RationalBooleSeventeenFlag
-- END GENERATED LITERAL DATA

namespace RKResearch.Certified.DIRK12RationalBooleSeventeenFlag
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
    (15519651840:ℤ)*((13:ℤ)*output packet (packet.clock^12)-D^13)=(-135139)*D^13 := by
  decide +kernel

theorem raw_mixed_checked :
    (3103930368:ℤ)*((130:ℤ)*output packet (packet.clock^2 * act packet (packet.clock^9))-
      D^13)=90851*D^13 := by
  decide +kernel

theorem two_prime_products : (40853:ℤ)*(-135139)+60768*90851=1 := by decide +kernel


end RKResearch.Certified.DIRK12RationalBooleSeventeenFlag

namespace RKResearch.Certified.DIRK12RationalBooleSeventeenFlag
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

end RKResearch.Certified.DIRK12RationalBooleSeventeenFlag

namespace RKResearch.Certified.DIRK12RationalBooleSeventeenFlag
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

end RKResearch.Certified.DIRK12RationalBooleSeventeenFlag

namespace RKResearch.Certified.DIRK12RationalBooleSeventeenFlag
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

end RKResearch.Certified.DIRK12RationalBooleSeventeenFlag

/-! The literal width-17 DIRK12 by integer structural flags and one
integer Bézout identity for the thirteenth bush and one mixed defect. -/
namespace RKResearch.Certified.DIRK12RationalBooleSeventeenFlag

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
    (15519651840:ℤ)*integerDefect bush13=(-135139)*D^13 := by
  unfold integerDefect bush13
  rw [Φ_bushyTree]
  change (15519651840:ℤ)*((13:ℤ)*(packet.w ⬝ᵥ ((matrix packet) *ᵥ (1:VI 17))^12)-
    D^13)=(-135139)*D^13
  rw [←act_eq,eq_of_eqV node_checked,←output_eq]
  exact raw_bush_checked

theorem integer_mixed_scaled :
    (3103930368:ℤ)*integerDefect mixed13=90851*D^13 := by
  unfold integerDefect mixed13
  rw [Φ,Φ_bushyTree,Φ_bushyTree]
  change (3103930368:ℤ)*((130:ℤ)*(packet.w ⬝ᵥ
    (((matrix packet) *ᵥ (1:VI 17))^2 *
      ((matrix packet) *ᵥ ((matrix packet) *ᵥ (1:VI 17))^9)))-D^13)=90851*D^13
  rw [←act_eq packet (1:VI 17),eq_of_eqV node_checked,
    ←act_eq packet (packet.clock^9),←output_eq]
  exact raw_mixed_checked

section Target

variable {R : Type*} [CommRing R]

def targetA (u : R) : Matrix (Fin 17) (Fin 17) R :=
  normalizedA packet u

def targetB (u : R) : Fin 17→R := normalizedB packet u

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
  have bb : f (-135139)=0 := clear _ b0
  have mm : f 90851=0 := clear _ m0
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

/-- The literal rational width-17 tableau specializes to every nonzero
commutative coefficient ring in which its actual denominator D is a unit. -/
theorem exists_exact_localization [Nontrivial R] (h : IsUnit (D:R)) :
    ∃ (U : Matrix (Fin 17) (Fin 17) R) (w : Fin 17→R),
      U.IsLowerTriangular ∧ U 0 0=0 ∧ (24:R)*U 1 1=1 ∧
      HasOrder 12 U w ∧ ¬ HasOrder 13 U w := by
  obtain ⟨v,hv⟩ := h.exists_right_inv
  exact ⟨targetA v,targetB v,normalized_lower packet v,first_diag v,second_diag v hv,
    target_order12 v hv,target_not_order13 v hv⟩

end Target
end RKResearch.Certified.DIRK12RationalBooleSeventeenFlag

#print axioms RKResearch.Certified.DIRK12RationalBooleSeventeenFlag.rational_order12
#print axioms RKResearch.Certified.DIRK12RationalBooleSeventeenFlag.target_not_order13
#print axioms RKResearch.Certified.DIRK12RationalBooleSeventeenFlag.exists_exact_localization
