module

public import RKCert.ReviewedNative.IntegerFixedFirstCircuit
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveSectionMap
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveSectionBezout

@[expose] public section

/-! Match the actual clock polynomial to the independently
checked S receipt at g=1, U=559. The omitted-row incidence
remains a separate proof obligation. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.G1Tensor
open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker
open RegularClock RegularClock.KroneckerSource Polynomial G1Receipt

def clockCircuit : Circuit :=
  tensorC (.add (intC 559) .y) (.mul (intC 559) .y) SymmetricSource.coefficients

def clockExpr : Packing.Expr := fixedFirst 1 clockCircuit

def clockCarry : ZP :=
  [-58781990258406956099555372101034185334462281847955296238793010870582768, -855643688753150441993286391597675033175033868942474004429120134532270492, -2376175027121738971363976917459677703798209066174739747827722371186669258, 11346790464947226705829526737807393958547990968251953621563192723013528060, 70179261181741799587359711891877068381613008625640795809477848659091238669, 41363551607549248461737466068300877127685030242061421223324810350998870968, -568282926658164667203397292634310747946637646471786054421492554157646121443, -1296040399710917775919260241561483033563977240349490327450679534801886435437, 1942349183264581163931492847015571577751386142168903604280889666336435717126, 8582795013181514019600600187859631802889668279041325493727125774291271715476, -2488743710138128684161153430685971716291002491192994756989860449171007592082, -28803283317989927146309552569402872297164651277521666944830954042968351017340, -571966316632487150717785682858986817127618442700081621932945671645603776116, 55084755199495912112893020842917379162038962545764692188788522841473368648891, 750541347361929286300189989744360968656287615301430143798018852925985469240, -58098598438846871535786863899342808446104413557244655516323497623765139739643, 8571913840552023210481722871844277230907496701068957381308591945027212240739, 26598085844103828140267954920862056595655428908739052897689566015463359412542, -9887103049951822355058893290851212021879299392112047347761224532188956431491]

def clockBase : ℕ := 474284397516047136454946754595585670566993857190463750305618264096412179005177856

def receiptExpr : Packing.Expr :=
  .plus (.atom sBlocks.flatten) (.coeff 1031 (.atom clockCarry))

set_option maxRecDepth 2048 in
/-- One exact bounded univariate match, with no bivariate
coefficients expanded. -/
theorem clock_section_check : Packing.equalCheck clockBase clockExpr receiptExpr=true := by decide

theorem archive_opposite_S_eq_receipt :
    archiveOppositeS (1:ZMod 1031) 559=receiptS := by
  let x : (ZMod 1031)[X] := X
  have check := Packing.eq_of_packed x clock_section_check
  have uadd : value (1:(ZMod 1031)[X]) x (.add (intC 559) .y)=559+x := by
    change value 1 x (intC 559)+x=_
    simp only [intC_value,Int.cast_ofNat]
  have umul : value (1:(ZMod 1031)[X]) x (.mul (intC 559) .y)=559*x := by
    change value 1 x (intC 559)*x=_
    simp only [intC_value,Int.cast_ofNat]
  have lhs : Packing.read x clockExpr=archiveOppositeS (1:ZMod 1031) 559 := by
    rw [clockExpr,clockCircuit,fixedFirst_value]
    simp only [Int.cast_one,tensorC_value,uadd,umul,archiveOppositeS,C_1,C_ofNat,x]
  have p0 : (1031:(ZMod 1031)[X])=0 := by
    calc
      _ = C (1031:ZMod 1031) := by rw [map_ofNat]
      _ = 0 := by rw [show (1031:ZMod 1031)=0 by decide,map_zero]
  have rhs : Packing.read x receiptExpr=receiptS := by
    simp only [receiptExpr,Packing.read,Int.cast_ofNat,p0,zero_mul,add_zero,receiptS,x]
  exact lhs.symm.trans (check.trans rhs)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.G1Tensor
