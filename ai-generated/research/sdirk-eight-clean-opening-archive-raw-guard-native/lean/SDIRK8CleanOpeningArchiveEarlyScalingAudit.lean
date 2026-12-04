module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveCofactorScaling

open RKResearch.Certified.SmallProjectiveCubicCut
open RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening

variable {R : Type*} [CommRing R]

private theorem audit_nodal_scaling (g v h : R) (p : Fin 6→Pair R) (i : Fin 4) :
    archiveParameterE g v (archiveRescaleDeck h p) i=h^4*archiveParameterE g v p i ∧
    archiveParameterO g v (archiveRescaleDeck h p) i=h^4*archiveParameterO g v p i :=
  ⟨archive_parameter_E_guard g v h p i,archive_parameter_O_guard g v h p i⟩

private theorem audit_cofactor_scaling (g u v h : R) (q : Fin 4→R) :
    archiveCofactorDeck g u v (fun k=>h*q k)=archiveRescaleDeck h (archiveCofactorDeck g u v q) ∧
    archiveCofactorFifth g u v (fun k=>h*q k)=archiveScalePair h (archiveCofactorFifth g u v q) :=
  ⟨archive_cofactor_deck_scale g u v h q,archive_cofactor_fifth_scale g u v h q⟩

#print axioms audit_nodal_scaling
#print axioms audit_cofactor_scaling
