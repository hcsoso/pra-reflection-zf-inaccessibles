import TimeTravelZF.CertificateMatchingLaw

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ClaimCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y a b d i : Term n}

namespace Matching
open Template (Row)
open TreeScan.Travel.Inputs (Test.termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {g p j k : Term n}
set_option maxHeartbeats 1500000


def suffix (ok : Proof Δ (args w x y)) (ctx : Proof Δ (envOk w g))
    (h : Row Δ w g (linksAt x y k)) (le : Proof Δ (lower k i)) :
    Row Δ w g (linksAt x y i) := by
  let j := remaining k i
  have pos : Proof Δ (lower k j) := withinOf ((addComm j i).eqTrans le)
  have eq : Proof Δ (.eq (remaining k j) i) :=
    (mapTwo .sub le.symmEq (.refl j)).eqTrans (cancelAdd i j)
  have r := (((allSteps j w g k h.code x y).impElim pos).impElim (.conjIntro ok ctx)).impElim h.check
  exact ⟨_,castLinks r eq⟩

/-- Read a runtime-selected slot in the conjunction exported by the claim.
It uses k - (i + 1) right projections followed by one left projection. -/
def select (ok : Proof Δ (args w x y)) (ctx : Proof Δ (envOk w g))
    (h : Row Δ w g (linksAt x y k))
    (lt : Proof Δ (lower k (.unary .succ i))) :
    Row Δ w g (entry i x y) :=
  first ok ctx (suffix ok ctx h lt)

end Matching
end TimeTravelZF.Arithmetic.Certificate.ClaimCode