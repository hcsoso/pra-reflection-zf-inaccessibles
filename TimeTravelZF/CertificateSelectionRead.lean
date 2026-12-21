import TimeTravelZF.CertificateSelectionLaw

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ClaimCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y a b d i : Term n}

namespace Selection
open Template (Row)
open TreeScan.Travel.Inputs (Test.termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {g p j k : Term n}
set_option maxHeartbeats 1500000


def suffix (ctx : Proof Δ (envOk (PairScope.pairWidth w) g))
    (h : Row Δ (PairScope.pairWidth w) g (linksAt k)) (le : Proof Δ (lower k i)) :
    Row Δ (PairScope.pairWidth w) g (linksAt i) := by
  let j := remaining k i
  have pos : Proof Δ (lower k j) := withinOf ((addComm j i).eqTrans le)
  have eq : Proof Δ (.eq (remaining k j) i) :=
    (mapTwo .sub le.symmEq (.refl j)).eqTrans (cancelAdd i j)
  have r := (((allSteps j w g k h.code).impElim pos).impElim ctx).impElim h.check
  exact ⟨_,castLinks r eq⟩

/-- Read a runtime-selected slot in the conjunction exported by the claim.
The number of eliminations is the difference between arity and index plus one
in the sense k - (i + 1). -/
def select (ctx : Proof Δ (envOk (PairScope.pairWidth w) g))
    (h : Row Δ (PairScope.pairWidth w) g (linksAt k))
    (lt : Proof Δ (lower k (.unary .succ i))) :
    Row Δ (PairScope.pairWidth w) g (entry i) :=
  first ctx (suffix ctx h lt)

end Selection
end TimeTravelZF.Arithmetic.Certificate.ClaimCode