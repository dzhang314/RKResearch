module
public import ERK12NativeCenteredCardinalFourthData
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.CardinalPair
open scoped Matrix
variable {R : Type*} [CommRing R]

def centerFourthMinor0Value (s t : R) : R :=
    -1078110*s^3*t^4 + 38811960*s^3*t^3 + 7742790*s^3*t^2 - 21954240*s^3*t
     - 16536960*s^3 + 3234330*s^2*t^5 - 38452590*s^2*t^4 - 21006810*s^2*t^3
     + 36361710*s^2*t^2 + 5163840*s^2*t - 2597760*s^2 - 2156220*s*t^6
     - 1796850*s*t^5 + 16008300*s*t^4 - 14538150*s*t^3 - 20770200*s*t^2
     + 9931680*s*t + 9964800*s + 1437480*t^6 + 522720*t^5
     + 2090880*t^4 - 1298880*t^3 - 4383720*t^2 + 1620000*t
     + 979200

theorem center_fourth_minor_0 (s t : R) :
    ((centerFourthMatrix s t).submatrix Fin.succ ((0:Fin 4).succAbove)).det=centerFourthMinor0Value s t := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply]
  change
    (990*s^3 + 990*s^2*t - 330*s^2 + 990*s*t^2      - 330*s*t - 735*s + 594*t^3 - 330*t^2      - 375*t + 201)*(165*t^2 - 297*t + 48)*(99*t^2 - 33*t + 48)
    - (990*s^3 + 990*s^2*t - 330*s^2 + 990*s*t^2      - 330*s*t - 735*s + 594*t^3 - 330*t^2      - 375*t + 201)*(264*t^3 - 66*t^2 - 42*t - 72)*(66*t - 264)
    - (330*t^3 - 330*t^2 - 102*t + 168)*(660*s^2 + 660*s*t - 330*s + 264*t^2      - 330*t - 42)*(99*t^2 - 33*t + 48)
    + (330*t^3 - 330*t^2 - 102*t + 168)*(264*t^3 - 66*t^2 - 42*t - 72)*(495*s + 99*t - 297)
    + (594*t^4 - 66*t^3 - 375*t^2 - 39*t      + 16)*(660*s^2 + 660*s*t - 330*s + 264*t^2      - 330*t - 42)*(66*t - 264)
    - (594*t^4 - 66*t^3 - 375*t^2 - 39*t      + 16)*(165*t^2 - 297*t + 48)*(495*s + 99*t - 297) = _
  simp only [centerFourthMinor0Value]
  ring

def centerFourthMinor1Value (s t : R) : R :=
    -718740*s^2*t^4 + 25874640*s^2*t^3 + 5161860*s^2*t^2 - 14636160*s^2*t
     - 11024640*s^2 + 2515590*s*t^5 - 31983930*s*t^4 - 19634670*s*t^3
     + 28455570*s*t^2 + 7080480*s*t - 570240*s - 1796850*t^6
     - 2874960*t^5 + 13656060*t^4 - 4181760*t^3 - 15256890*t^2
     + 4609440*t + 5270400

theorem center_fourth_minor_1 (s t : R) :
    ((centerFourthMatrix s t).submatrix Fin.succ ((1:Fin 4).succAbove)).det=centerFourthMinor1Value s t := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply]
  change
    (660*s^2 + 660*s*t - 330*s + 660*t^2      - 330*t - 402)*(165*t^2 - 297*t + 48)*(99*t^2 - 33*t + 48)
    - (660*s^2 + 660*s*t - 330*s + 660*t^2      - 330*t - 402)*(264*t^3 - 66*t^2 - 42*t - 72)*(66*t - 264)
    - (330*t^3 - 330*t^2 - 102*t + 168)*(495*s + 495*t - 297)*(99*t^2 - 33*t + 48)
    + (330*t^3 - 330*t^2 - 102*t + 168)*(264*t^3 - 66*t^2 - 42*t - 72)*(396)
    + (594*t^4 - 66*t^3 - 375*t^2 - 39*t      + 16)*(495*s + 495*t - 297)*(66*t - 264)
    - (594*t^4 - 66*t^3 - 375*t^2 - 39*t      + 16)*(165*t^2 - 297*t + 48)*(396) = _
  simp only [centerFourthMinor1Value]
  ring

def centerFourthMinor2Value (s t : R) : R :=
    -5390550*s^4*t^2 + 1796850*s^4*t - 2613600*s^4 + 6468660*s^3*t^3
     + 1437480*s^3*t^2 - 8690220*s^3*t - 3659040*s^3 - 3234330*s^2*t^4
     + 34499520*s^2*t^3 + 10519740*s^2*t^2 - 23685750*s^2*t - 12806640*s^2
     + 2156220*s*t^5 - 36296370*s*t^4 - 36067680*s*t^3 + 26430030*s*t^2
     + 19768320*s*t + 2851200*s - 1437480*t^5 + 17249760*t^4
     - 7579440*t^3 - 21455280*t^2 + 6118200*t + 8218800

theorem center_fourth_minor_2 (s t : R) :
    ((centerFourthMatrix s t).submatrix Fin.succ ((2:Fin 4).succAbove)).det=centerFourthMinor2Value s t := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply]
  change
    (660*s^2 + 660*s*t - 330*s + 660*t^2      - 330*t - 402)*(660*s^2 + 660*s*t - 330*s + 264*t^2      - 330*t - 42)*(99*t^2 - 33*t + 48)
    - (660*s^2 + 660*s*t - 330*s + 660*t^2      - 330*t - 402)*(264*t^3 - 66*t^2 - 42*t - 72)*(495*s + 99*t - 297)
    - (990*s^3 + 990*s^2*t - 330*s^2 + 990*s*t^2      - 330*s*t - 735*s + 594*t^3 - 330*t^2      - 375*t + 201)*(495*s + 495*t - 297)*(99*t^2 - 33*t + 48)
    + (990*s^3 + 990*s^2*t - 330*s^2 + 990*s*t^2      - 330*s*t - 735*s + 594*t^3 - 330*t^2      - 375*t + 201)*(264*t^3 - 66*t^2 - 42*t - 72)*(396)
    + (594*t^4 - 66*t^3 - 375*t^2 - 39*t      + 16)*(495*s + 495*t - 297)*(495*s + 99*t - 297)
    - (594*t^4 - 66*t^3 - 375*t^2 - 39*t      + 16)*(660*s^2 + 660*s*t - 330*s + 264*t^2      - 330*t - 42)*(396) = _
  simp only [centerFourthMinor2Value]
  ring

def centerFourthMinor3Value (s t : R) : R :=
    -3593700*s^4*t + 14374800*s^4 + 3593700*s^3*t^2 + 10781100*s^3*t
     - 2613600*s^3 - 1078110*s^2*t^3 + 9343620*s^2*t^2 + 5259870*s^2*t
     - 13329360*s^2 - 718740*s*t^4 + 16531020*s*t^3 - 1960200*s*t^2
     - 19471320*s*t + 8648640*s + 1796850*t^5 + 2874960*t^4
     - 4769820*t^3 - 522720*t^2 + 5562810*t - 4514400

theorem center_fourth_minor_3 (s t : R) :
    ((centerFourthMatrix s t).submatrix Fin.succ ((3:Fin 4).succAbove)).det=centerFourthMinor3Value s t := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply]
  change
    (660*s^2 + 660*s*t - 330*s + 660*t^2      - 330*t - 402)*(660*s^2 + 660*s*t - 330*s + 264*t^2      - 330*t - 42)*(66*t - 264)
    - (660*s^2 + 660*s*t - 330*s + 660*t^2      - 330*t - 402)*(165*t^2 - 297*t + 48)*(495*s + 99*t - 297)
    - (990*s^3 + 990*s^2*t - 330*s^2 + 990*s*t^2      - 330*s*t - 735*s + 594*t^3 - 330*t^2      - 375*t + 201)*(495*s + 495*t - 297)*(66*t - 264)
    + (990*s^3 + 990*s^2*t - 330*s^2 + 990*s*t^2      - 330*s*t - 735*s + 594*t^3 - 330*t^2      - 375*t + 201)*(165*t^2 - 297*t + 48)*(396)
    + (330*t^3 - 330*t^2 - 102*t + 168)*(495*s + 495*t - 297)*(495*s + 99*t - 297)
    - (330*t^3 - 330*t^2 - 102*t + 168)*(660*s^2 + 660*s*t - 330*s + 264*t^2      - 330*t - 42)*(396) = _
  simp only [centerFourthMinor3Value]
  ring


end RKResearch.Certified.Graded.ERK12.CardinalPair
end
