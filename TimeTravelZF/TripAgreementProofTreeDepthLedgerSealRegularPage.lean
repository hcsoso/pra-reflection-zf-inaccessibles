import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealRegularSync

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}
namespace Depth
open Library
open Reindex Lowering Placement Funding
open Cert.Vault.Special
variable {ctx xs ann refs stack trees ms cs pc : Term n} {R : Formula n}
open Exit Annotation
variable {driver : Program 4} {gate : Program 1}
open Track.Batch

open Inputs (pick)
open Library.Encode Source.Quote
variable {idx o m : Nat} {path : List Bool} {Γ : Ctx}
namespace Ledger
variable {labels next flag mark : Term n}

namespace Seal.Regular
open TriggerDraw

variable {m : Term n}

def base (N g s y : Term n) := originAt N (pinned N g s y) (Anchor.index s g)
def sheet (N g s y : Term n) := snd (Birth.roof N (base N g s y))

def indicesEq (y : Term n) (ok : Proof Δ (Anchor.valid N g s)) (pos : Proof Δ (nonzeroTerm (amount s))) :
    Proof Δ (.eq (count (base N g s y)) (firstRoof s)) :=
  (Cert.Vault.Special.widthAt _ _ _).eqTrans (savedPosition y ok pos)

def savedEq (y a d m : Term n) (ok : Proof Δ (Anchor.valid N g s)) (pos : Proof Δ (nonzeroTerm (amount s))) :
    let j := count (base N g s y)
    Proof Δ (.eq (saved s a y d m) (Travel.denial j (.unary .succ j) (frame a y) (stash d m))) := by
  have e := (indicesEq y ok pos).symmEq
  have top := (addSucc (Δ := Δ) (firstRoof s) .zero).eqTrans
    (mapOne .succ ((addZero _).eqTrans e))
  exact mapTwo .nodeCode (.refl _) (mapTwo .pairCode e (mapTwo .pairCode top (.refl _)))

def sheetControls (y : Term n) (ok : Proof Δ (Anchor.valid N g s)) (pos : Proof Δ (nonzeroTerm (amount s)))
    (large : Proof Δ (Internal.lower N (.numeral 2))) :
    Proof Δ (.eq (snd (snd (sheet N g s y))) (pair (.unary .pred N) (.unary .succ y))) := by
  let q := base N g s y
  let b := Birth.mid N (pinned N g s y) (Anchor.index s g) (.numeral 2)
  have last := Birth.controlsBirth (Δ := Δ) N (Birth.roof N q) .zero
  have out := (Birth.controlsMap (Birth.finish (Δ := Δ) N b .zero)).eqTrans last
  exact out.symmEq.eqTrans (offerControls y ok pos large)

def renewalKey (y : Term n) (ok : Proof Δ (Anchor.valid N g s)) (pos : Proof Δ (nonzeroTerm (amount s)))
    (large : Proof Δ (Internal.lower N (.numeral 2))) :
    Proof Δ (.eq (snd (snd (sheet N g s y)))
      (pair (.unary .pred (credit (fresh N (base N g s y)))) (.unary .succ y))) :=
  (sheetControls y ok pos large).eqTrans
    (mapTwo .pairCode (mapOne .pred (freshCredit _ _).symmEq) (.refl _))

def restore (t a d v j z y : Term n) (ok : Proof Δ (Anchor.valid N g s)) (pos : Proof Δ (nonzeroTerm (amount s)))
    (large : Proof Δ (Internal.lower N (.numeral 2))) :
    Proof Δ (.eq (controls (result t a d (sheet N g s y) v j z))
      (pair (.unary .pred N) (.unary .succ y))) :=
  (Exit.restoredControls _ _ _ _ _ _ _).eqTrans (sheetControls y ok pos large)

end Seal.Regular
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
