module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1StripFit

@[expose] public section

/-! Exact witnesses for this manifest-selected band packet.
Only eight-wide strips of canonical coefficient lists are read.
Checked strip integers occur once; the band values use exact shifts. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
open RegularClock
open IntegerPolyRootReplay IntegerPolyRootReplay.QuadraticAffine IntegerPolyRootReplay.Packing

def centerOneBand0ImagRadix : ℕ := 26959946667150639794667015087019630673637144422540572481103610249216
def centerOneBand0ImagStripCap : ℕ := 13164036458569648337239753460458804039861886925068638906788872192

private def q0Tail : ℕ→List (List ZP)
  | 0=>[SymmetricSource.q0]
  | i+1=>mapDiagonalLists (List.drop 8) (q0Tail i)

private def q0Strip (projection : Base→ℤ) (i : ℕ) : Expr :=
  centerOneBand projection 0 (mapDiagonalLists (List.take 8) (q0Tail i))

private theorem q0_final_empty : emptyDiagonals (q0Tail 4)=true := by decide

def centerOneBand0ImagStrips : List (ℤ×ℕ) :=
  [(-4106292426858512613139710430467051565563124089689009106150481691384828264464034262531471381450286021563210467543880430511159163360800367919986911025719009671739977587269477367669488847260771086031066472175808838419994314976494029944242392018094504799798333181410537958629920696012724529085675062813470160104887300007605585570114977696410393854906146246923866137202685635312961067618215275077860577202824288755392128925747019028181735339141682818126238858901949542007213970602894368141605842515968,centerOneBand0ImagStripCap),
   (-13378769956654234573554344814656628741432039497904022155780627614123124082475579754677323233758759415322074284320010297324697101955027234016159937990941971545130666286224855184565765016754983714799982357341585477789558742336061086471891382871571793029300295981959558790874650039146435449529914883897215210957954614729687157098854673034324403367708823010082224783962552684288497219616161181720261166568128188916470643511051902531467885019913268535543441353967862001351321899729669754295102485288838150356992,centerOneBand0ImagStripCap),
   (-1955030508307359653401522226272244158780322200127788087708959219053499992690459572767772652903689989740704210287702512205986574030350523506778963882807090129881485178137178077015456338825927925355600600016434733891438108916041595968577129669783741708503239705665510821894959620090551398397097678827421923502713267978865386218491431908241107733032185295211539229424849108949539074952936858084705293218331720228221869577709983138410846551306928232246991821106625928204794563439076820542919668628073440073985556480,centerOneBand0ImagStripCap),
   (11923535830359311512530054818365949183663481323795145064548376085908910159363976988365462579977068481574666066385479197867707750588035042173553897785070142841953071621168902840051086476474134260594921256921365654971265214875678637884760399850166730703866125509606376230748045224000284776682631344121822845752574542726303530926119119027780044233610905862945480309908763977043321819253526095727032724778049899721646994328655039970162478415872000,centerOneBand0ImagStripCap)]

def centerOneBand0ImagData : ℤ×ℕ :=
  joinDiagonalStrips (centerOneBand0ImagRadix:ℤ) 8 centerOneBand0ImagStrips

private theorem q0_imag0 :
    Packing.read (centerOneBand0ImagRadix:ℤ) (q0Strip Zsqrtd.im 0)=(centerOneBand0ImagStrips[0]!).1 ∧
      Packing.bound (q0Strip Zsqrtd.im 0)≤(centerOneBand0ImagStrips[0]!).2 := by
  constructor
  · rw [q0Strip,centerOneBand]
    decide
  · rw [q0Strip,centerOneBand]
    decide

private theorem q0_imag1 :
    Packing.read (centerOneBand0ImagRadix:ℤ) (q0Strip Zsqrtd.im 1)=(centerOneBand0ImagStrips[1]!).1 ∧
      Packing.bound (q0Strip Zsqrtd.im 1)≤(centerOneBand0ImagStrips[1]!).2 := by
  constructor
  · rw [q0Strip,centerOneBand]
    decide
  · rw [q0Strip,centerOneBand]
    decide

private theorem q0_imag2 :
    Packing.read (centerOneBand0ImagRadix:ℤ) (q0Strip Zsqrtd.im 2)=(centerOneBand0ImagStrips[2]!).1 ∧
      Packing.bound (q0Strip Zsqrtd.im 2)≤(centerOneBand0ImagStrips[2]!).2 := by
  constructor
  · rw [q0Strip,centerOneBand]
    decide
  · rw [q0Strip,centerOneBand]
    decide

private theorem q0_imag3 :
    Packing.read (centerOneBand0ImagRadix:ℤ) (q0Strip Zsqrtd.im 3)=(centerOneBand0ImagStrips[3]!).1 ∧
      Packing.bound (q0Strip Zsqrtd.im 3)≤(centerOneBand0ImagStrips[3]!).2 := by
  constructor
  · rw [q0Strip,centerOneBand]
    decide
  · rw [q0Strip,centerOneBand]
    decide

private theorem q0_imag_strips :
    DiagonalStripsFit centerOneBand0ImagRadix Zsqrtd.im 0 8 centerOneBand0ImagStrips [SymmetricSource.q0] :=
  ⟨q0_imag0.1,q0_imag0.2,q0_imag1.1,q0_imag1.2,q0_imag2.1,q0_imag2.2,q0_imag3.1,q0_imag3.2,q0_final_empty⟩

theorem center_one_band0_imag_prepend {ps : List (List (List ZP))} {vs : List (ℤ×ℕ)}
    (tail : BandsFit centerOneBand0ImagRadix Zsqrtd.im 1 ps vs) :
    BandsFit centerOneBand0ImagRadix Zsqrtd.im 0 ([SymmetricSource.q0]::ps)
      (centerOneBand0ImagData::vs) :=
  bands_fit_cons_of_diagonal_strips centerOneBand0ImagRadix Zsqrtd.im 0 8 q0_imag_strips (tail)

theorem center_one_band0_imag_fit :
    BandsFit centerOneBand0ImagRadix Zsqrtd.im 0
      [[SymmetricSource.q0]] [centerOneBand0ImagData] :=
  center_one_band0_imag_prepend trivial

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
