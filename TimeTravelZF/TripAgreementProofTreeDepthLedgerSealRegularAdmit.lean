import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealRegularGate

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

namespace Gate
open Annotation (origin counter)

def issue (a y : Term n) (ok : Proof Δ (Anchor.valid N g s)) (pos : Proof Δ (nonzeroTerm (amount s)))
    (large : Proof Δ (Internal.lower N (.numeral 2))) :
    Proof Δ (matchesRow question (Regular.frame a y) depsCtx (sheet N g s y) (fresh N (base N g s y))) := by
  have reps := Proof.conjLeft (Env.unpack (Proof.refl (Δ := Δ) (Regular.frame a y)))
  have first := (mapOne .leftCode (mapOne .pred reps)).eqTrans (headEq _ _)
  have rest := (mapOne .rightCode (mapOne .pred reps)).eqTrans (tailEq _ _)
  have second := (mapOne .leftCode (mapOne .pred rest)).eqTrans (headEq _ _)
  have args := mapTwo .nodeCode first (mapTwo .nodeCode second (.refl .zero))
  have eq := mapTwo .pairCode (.refl .one) (mapTwo .pairCode (.refl .zero)
    (mapTwo .pairCode (.refl .zero) (mapTwo .pairCode args (.refl .zero))))
  exact .conjIntro (.refl _) (.conjIntro eq.symmEq (.conjIntro (.refl _)
    ((renewalKey y ok pos large).eqTrans (mapTwo .pairCode (.refl _) (mapOne .succ second.symmEq)))))

def admit (a y d m log ann refs : Term n)
    (ok : Proof Δ (Anchor.valid N g s)) (pos : Proof Δ (nonzeroTerm (amount s)))
    (large : Proof Δ (Internal.lower N (.numeral 2))) :
    let q := base N g s y
    Proof Δ (Mixed.guarded code (Regular.frame a y)
      (Mixed.item (size log) question (count q) (fresh N q) .zero .zero (Regular.frame a y)
        (sheet N g s y) depsCtx (stash d m) ann refs)) := by
  refine .conjIntro ?_ (write _ _ _ _ _ _ _ (issue a y ok pos large))
  exact positiveOf (replaceBound (pairFields.left _ _).symmEq (.refl _) (withinSelf .one))

def restoreAt (s' : Term n)
    (row : Proof Δ (.eq (.unary code (Links.target t r)) .one))
    (live : Proof Δ (Denials.live N s (keyDot t) (markDot t) (origin t) (keyData t) (markData t)
      (Annotation.page t) (Annotation.pivot t) f)) :
    Proof Δ (.conj (.eq (amount (Mixed.boardFor s' t)) (.unary .pred N))
      (.eq (pin (Mixed.boardFor s' t)) (.unary .succ (secondRep (Annotation.frame t))))) := by
  have check := read (k := Links.number r) (f := sourceF r) (j := origin t) (v := Annotation.pivot t)
    (pc := counter t) (l := Annotation.left t) (w := Annotation.frame t) (u := Annotation.page t)
    (ctx := Links.context r) (xs := Annotation.deps t) (ann := notes r) (refs := children r) row
  exact recover s' live (.conjRight (.conjRight (.conjRight check)))

end Gate

end Seal.Regular
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
