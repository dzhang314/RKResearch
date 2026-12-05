module

public import RKCert.ReviewedNative.IntegerPolyRootReplay

@[expose] public section

/-! Short one-variable top-cofactor receipt, generated from the
pinned public full-H arithmetic pilot. Its equality to the actual
leading cofactor still needs the native interpolation. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LeadingQSection
open IntegerPolyRootReplay

def qCoeffs : Fin 4→ZP
  | 0=>[0, 0, 0, 0, 74, 833, 995, 663, 15, 445, 283, 261, 223, 614, 961, 592, 37, 399, 1028, 619, 639, 182, 611, 441, 372, 76, 874, 679]
  | 1=>[0, 0, 0, 0, 0, 485, 751, 10, 129, 539, 499, 239, 523, 929, 318, 136, 362, 337, 679, 847, 281, 135, 40, 367, 970, 481, 274, 405, 679]
  | 2=>[0, 0, 0, 0, 0, 370, 934, 246, 497, 211, 560, 968, 614, 468, 269, 877, 445, 810, 799, 101, 359, 874, 982, 993, 92, 824, 863, 195, 679]
  | _=>[0, 0, 0, 0, 0, 0, 363, 900, 965, 922, 53, 844, 386, 135, 487, 193, 867, 869, 661, 844, 703, 413, 724, 886, 804, 967, 431, 599, 757, 679]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LeadingQSection
