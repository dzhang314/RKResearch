module
public import SDIRKSevenAAStripExact
public import SDIRKSevenAAPowerJetCompiled
public import SDIRKSevenAAHensel3Compiled

public section
namespace RKResearch.Certified.MixedResidue.AAFour

/-- Optional unconditional arithmetic endpoint. No compiler axiom is
needed by the separate original tableau wrapper taking explicit receipts. -/
theorem aa_joint_strip_dvd : aaJointStrip∣aaJointResultant :=
  aa_joint_strip_dvd_of_jet_replays hensel0CompiledReceipt hensel1CompiledReceipt
    hensel3CompiledReceipt hensel4CompiledReceipt

#print axioms aa_joint_strip_dvd

end RKResearch.Certified.MixedResidue.AAFour
end
