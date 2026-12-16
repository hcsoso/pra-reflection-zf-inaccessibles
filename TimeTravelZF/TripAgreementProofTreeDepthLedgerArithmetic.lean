import TimeTravelZF.TripAgreementProofTreeDepthLedgerSupplyCases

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

variable (old : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (joint : Proof Δ (checks labels N p s log stack trees ctx xs cs))
include old joint

def numericAtom {j : Nat} (kind : j = 6 ∨ j = 7)
    (denied : Proof Δ (mem ctx (neg (tagTerm j f))))
    (arith : Proof Δ (Deep.returned log trees ctx ann refs cs (tagTerm j f) Calc.unit
      (atom w (tagTerm j f) Calc.unit))) :
    Proof Δ (together labels N p s log stack trees ctx ann refs cs (tagTerm j f) Calc.unit
      (atom w (tagTerm j f) Calc.unit)) :=
  .conjIntro (Guard.numericAtom old (Joint.guard joint) kind denied)
    (.conjIntro arith (State.invoke (Joint.book joint) old (.conjLeft (Joint.guard joint))
      denied (Calc.plain (by omega)) (TreeCheck.leaf (by omega)
        (TreeCheck.other (by omega) (by omega) (by omega) (by omega) (by omega)))))

def numericWitness (k : Term n) (denied : Proof Δ (mem ctx (neg (tagTerm 11 (tagTerm 6 f)))))
    (arith : Proof Δ (Deep.returned log trees ctx ann refs cs (tagTerm 11 (tagTerm 6 f))
      (Calc.witness k) (Calc.tree w f k))) :
    Proof Δ (together labels N p s log stack trees ctx ann refs cs (tagTerm 11 (tagTerm 6 f))
      (Calc.witness k) (Calc.tree w f k)) :=
  .conjIntro (Guard.numericWitnessEq old (Joint.guard joint) k denied)
    (.conjIntro arith (State.invoke (Joint.book joint) old (.conjLeft (Joint.guard joint))
      denied (Calc.treeValid k) (TreeCheck.number (TreeCheck.leaf (by decide)
        (TreeCheck.other (by decide) (by decide) (by decide) (by decide) (by decide))))))

def rowEq {a b : Num} {e : Aux.Equation} (same : Builds Δ (Encode.env Γ) ctx)
    (yes : e.check Γ a b = true) (hit : Proof Δ (mem ctx (joinCode 5 (val (num a)) c)))
    (denied : Proof Δ (mem ctx (neg (joinCode 5 (val (num b)) c)))) :
    let arg := Exit.get ctx xs (joinCode 5 (val (num a)) c)
    let out := joinCode 5 (val (num b)) c
    Proof Δ (together labels N p s log stack trees ctx ann refs cs out arg (atom w out arg)) := by
  have top := Facts.lookupRow (c := a) old (State.active (Joint.book joint)) hit
  have eq := Library.Eval.frameCalculation
    (Truth.equations (Deep.current old (Joint.sound joint)) same) yes
  have h := Subject.change (.refl _) (.refl _) eq top
  exact .conjIntro (Guard.rowEq old (Joint.guard joint) hit denied)
    (.conjIntro (Deep.rowEq old (Joint.sound joint) _ denied)
      (State.invoke (Joint.book joint) old (.conjLeft (Joint.guard joint)) denied
        (Calc.plain (by decide)) (TreeCheck.leaf (by decide) (Facts.rowAt (a := b) (.refl _) h))))

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
