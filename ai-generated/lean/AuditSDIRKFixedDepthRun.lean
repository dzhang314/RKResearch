module

public import RKCert.ReviewedNative.SDIRKFixedDepthRun

public section

open RKResearch.Certified.SDIRKReusableCohorts

#check @entrySamplePlace
#check @FixedDepthEntry.sampleCohort
#check @FixedDepthEntry.sampleCohort_banks
#check @FixedDepthEntry.runState
#check @FixedDepthRunState.exists_paidSucc
#check @fixedDepthRunWidth
#check @FixedDepthEntry.exists_paidRun
#print axioms entrySamplePlace
#print axioms FixedDepthEntry.sampleCohort
#print axioms FixedDepthEntry.sampleCohort_banks
#print axioms FixedDepthEntry.runState
#print axioms FixedDepthRunState.exists_paidSucc
#print axioms fixedDepthRunWidth
#print axioms FixedDepthEntry.exists_paidRun

/-- Instantiation through the first steady birth (not just the warmup). -/
example {K : Type*} [Field K] {P L extra N : ℕ} (E : FixedDepthEntry K P L extra)
    (big : 10≤L) (far : fixedDepthFirstLoan L≤N) (within : 2*N+1≤P) (paid : (P.factorial : K)≠0)
    (box : Finset K) (wide : 2*N+1+5*(L*L)<box.card) :
    ∃ B : FixedDepthNoncopyBook E N box,
      Nonempty (FixedDepthRunState B (fixedDepthFirstLoan L) (fixedDepthRunWidth L extra (L-1))) :=
  E.exists_paidRun (L-1) big far far within paid box wide
