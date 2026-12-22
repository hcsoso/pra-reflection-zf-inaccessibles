import TimeTravelZF.CertificateSessionMinimumSeedProposalBookReduction
import TimeTravelZF.CertificateSessionMinimumSeedProposalBookTermsWidthRun
import TimeTravelZF.CertificateSessionMinimumSeedProposalBookWidthDispatch
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup.Restricted.WithParts
open Program PRLogic PRA Scan Assembly Parameter
open Inaccessible.Induction.Transfer
open ScanTable.LaunchCode.ForEngine.Outer
set_option maxRecDepth 7800
set_option maxHeartbeats 450000

def operands : Descent.Width.AtomicProof.OperandWidth Descent.Terms.machine := by
  intro n Δ k x j g z f ht hj can rows
  exact Descent.Terms.checked z f ht hj can rows

theorem reduceEntries (k : Nat) (i j : Index.Idx)
    (read : Index.entry i = variableRead) (give : Index.entry j = variableGive) :
    Results k :=
  reduceWidth k (admitted k (.zero 1) i j read give)
    (Descent.Width.AtomicProof.certified operands) Descent.Width.binderValid

end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup.Restricted.WithParts
