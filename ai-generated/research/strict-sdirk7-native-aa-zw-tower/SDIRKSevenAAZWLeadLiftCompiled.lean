module
public import SDIRKSevenAAZWLeadSound
public import SDIRKSevenAAZWLeadCompiled

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

/-- Optional literal F-leader proof using exactly its one isolated
compiler leaf; no H Bézout or cubic-inverse certificate is assumed. -/
theorem aaGlobalFLeader_compiled : IsUnit (aaResFCoeffs (Fin.last 30)) :=
  aaGlobalFLeader_of_replay aaFLeadTableCompiled

#print axioms aaGlobalFLeader_compiled

end RKResearch.Certified.MixedResidue.AAFour
end
