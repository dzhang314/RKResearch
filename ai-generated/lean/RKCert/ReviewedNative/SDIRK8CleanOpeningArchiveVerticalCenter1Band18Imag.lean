module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1StripFit

@[expose] public section

/-! Exact witnesses for this manifest-selected band packet.
Only eight-wide strips of canonical coefficient lists are read.
Checked strip integers occur once; the band values use exact shifts. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
open RegularClock
open IntegerPolyRootReplay IntegerPolyRootReplay.QuadraticAffine IntegerPolyRootReplay.Packing

def centerOneBand18ImagRadix : ℕ := 26959946667150639794667015087019630673637144422540572481103610249216
def centerOneBand18ImagStripCap : ℕ := 13164036458569648337239753460458804039861886925068638906788872192

private def q18Tail : ℕ→List (List ZP)
  | 0=>[SymmetricSource.q18]
  | i+1=>mapDiagonalLists (List.drop 8) (q18Tail i)

private def q18Strip (projection : Base→ℤ) (i : ℕ) : Expr :=
  centerOneBand projection 18 (mapDiagonalLists (List.take 8) (q18Tail i))

private theorem q18_final_empty : emptyDiagonals (q18Tail 6)=true := by decide

def centerOneBand18ImagStrips : List (ℤ×ℕ) :=
  [(-2735701550849198428675309898228616054427208727828024292149432812361400638882700763779013140825354671161255499165041726096658348689102144551578532256487430047390586212453415868662297651831616323614732302196800271127867229895351502012232147679929671723727021723975884965950823618168704730468355977752897262877955876775605961990919100220323192910659634411242593908115668733520851790753513007536783999639684201156601407160135702893999477498951675793881536021126037920672822643239872813459087544141440,centerOneBand18ImagStripCap),
   (-20313813364703128934657408995631325083695221382261818426281091782920278409893208152209551901626578261594764723262933461973709215579497775576941561165745093625856950834270587870829584443178071422521423899533418639418462276135349873342316720020326228614611428682122714016250198836003430473197286629367624545530624650724457229705532389023619696562466263583268476160215967354066138811255915937587987527632260915204010744840156589021516553581908295153090021650868336637350178332611130782890499927208377703096320,centerOneBand18ImagStripCap),
   (-85703649028804251057291082715908740884696506873788144645176193465568335057471424167566836525852289932171160296803779088680094998269356238688053351904991416099914098385553169156022077452941381005167618455288281106681403419330185572461871713184806328688251025553166350739667819437376141403000194227601678816513391786131087353028031448682234030795097468080052404169787540252341764051306741085412958582553658291044552943130881025132686851595434966112167330249122503434537139314231404758774127862720683837418635264000,centerOneBand18ImagStripCap),
   (-296215575427000735539203171769522590736835465628110266907839921021860583137233063576892924634002211476814426416956074531997965171310871894561893047973683412966419393337346701812003836197607414625931528141692836559731774114131603712529702923874583647975438762723261678472871396743584007267070611663446547729720003294555040344956326137337760578863157330093477560791261986892394488624137423682390373416416219830503026504203413707111183279088483919985182772956614916066872973565971005454912099737633881097488459366400000,centerOneBand18ImagStripCap),
   (-62594445014081071056142561429960246270329337505404144336851708017571135147074832116869754250295880772576545649662087836719456120459865376966375298670158812405552076287737471497763367111253517699739352072673528895590736464933197794175367324687085117492284703724572846589957059928887889859327698881940049485594837427555198080792871489485371559447838919526382796864775438225014628987018724110648753138389361477601725813157644434413267147248073179331141920894120428626364695448855792436782525845370546989182222336000000,centerOneBand18ImagStripCap),
   (11287659108361234234532623342201525702130239961034402508776481997191666482916274999256873569803410150767586884220307732389722351912002958507692434781524010612101281218560000000,centerOneBand18ImagStripCap)]

def centerOneBand18ImagData : ℤ×ℕ :=
  joinDiagonalStrips (centerOneBand18ImagRadix:ℤ) 8 centerOneBand18ImagStrips

private theorem q18_imag0 :
    Packing.read (centerOneBand18ImagRadix:ℤ) (q18Strip Zsqrtd.im 0)=(centerOneBand18ImagStrips[0]!).1 ∧
      Packing.bound (q18Strip Zsqrtd.im 0)≤(centerOneBand18ImagStrips[0]!).2 := by
  constructor
  · rw [q18Strip,centerOneBand]
    decide
  · rw [q18Strip,centerOneBand]
    decide

private theorem q18_imag1 :
    Packing.read (centerOneBand18ImagRadix:ℤ) (q18Strip Zsqrtd.im 1)=(centerOneBand18ImagStrips[1]!).1 ∧
      Packing.bound (q18Strip Zsqrtd.im 1)≤(centerOneBand18ImagStrips[1]!).2 := by
  constructor
  · rw [q18Strip,centerOneBand]
    decide
  · rw [q18Strip,centerOneBand]
    decide

private theorem q18_imag2 :
    Packing.read (centerOneBand18ImagRadix:ℤ) (q18Strip Zsqrtd.im 2)=(centerOneBand18ImagStrips[2]!).1 ∧
      Packing.bound (q18Strip Zsqrtd.im 2)≤(centerOneBand18ImagStrips[2]!).2 := by
  constructor
  · rw [q18Strip,centerOneBand]
    decide
  · rw [q18Strip,centerOneBand]
    decide

private theorem q18_imag3 :
    Packing.read (centerOneBand18ImagRadix:ℤ) (q18Strip Zsqrtd.im 3)=(centerOneBand18ImagStrips[3]!).1 ∧
      Packing.bound (q18Strip Zsqrtd.im 3)≤(centerOneBand18ImagStrips[3]!).2 := by
  constructor
  · rw [q18Strip,centerOneBand]
    decide
  · rw [q18Strip,centerOneBand]
    decide

private theorem q18_imag4 :
    Packing.read (centerOneBand18ImagRadix:ℤ) (q18Strip Zsqrtd.im 4)=(centerOneBand18ImagStrips[4]!).1 ∧
      Packing.bound (q18Strip Zsqrtd.im 4)≤(centerOneBand18ImagStrips[4]!).2 := by
  constructor
  · rw [q18Strip,centerOneBand]
    decide
  · rw [q18Strip,centerOneBand]
    decide

private theorem q18_imag5 :
    Packing.read (centerOneBand18ImagRadix:ℤ) (q18Strip Zsqrtd.im 5)=(centerOneBand18ImagStrips[5]!).1 ∧
      Packing.bound (q18Strip Zsqrtd.im 5)≤(centerOneBand18ImagStrips[5]!).2 := by
  constructor
  · rw [q18Strip,centerOneBand]
    decide
  · rw [q18Strip,centerOneBand]
    decide

private theorem q18_imag_strips :
    DiagonalStripsFit centerOneBand18ImagRadix Zsqrtd.im 18 8 centerOneBand18ImagStrips [SymmetricSource.q18] :=
  ⟨q18_imag0.1,q18_imag0.2,q18_imag1.1,q18_imag1.2,q18_imag2.1,q18_imag2.2,q18_imag3.1,q18_imag3.2,q18_imag4.1,q18_imag4.2,q18_imag5.1,q18_imag5.2,q18_final_empty⟩

theorem center_one_band18_imag_prepend {ps : List (List (List ZP))} {vs : List (ℤ×ℕ)}
    (tail : BandsFit centerOneBand18ImagRadix Zsqrtd.im 19 ps vs) :
    BandsFit centerOneBand18ImagRadix Zsqrtd.im 18 ([SymmetricSource.q18]::ps)
      (centerOneBand18ImagData::vs) :=
  bands_fit_cons_of_diagonal_strips centerOneBand18ImagRadix Zsqrtd.im 18 8 q18_imag_strips (tail)

theorem center_one_band18_imag_fit :
    BandsFit centerOneBand18ImagRadix Zsqrtd.im 18
      [[SymmetricSource.q18]] [centerOneBand18ImagData] :=
  center_one_band18_imag_prepend trivial

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
