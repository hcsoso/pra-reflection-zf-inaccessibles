import TimeTravelZF.TripAgreementProofTreeDepthLedgerMinimumDispatch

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

namespace Minimum.Reply

def base (w : Term n) :=
  Env.packed .zero .zero .zero (pair (Env.obj w) (tl (Env.nums w)))

def indexOf (w : Term n) := hd (Env.nums w)

def owner (A : F) (matchAt : Proof Δ (Gate.matchesRow A f w ctx)) :
    Proof Δ (Context.equalEnv (frame (base w) (indexOf w)) w) := by
  have unpack := Env.unpack (Proof.refl (Δ := Δ) (base w))
  have extended := Env.extendEq (Δ := Δ) true (base w) (indexOf w)
  have numbers := Proof.conjLeft (Proof.conjRight (Proof.conjRight matchAt))
  exact .conjIntro ((Proof.conjLeft extended).eqTrans (.conjLeft unpack))
    ((Proof.conjRight extended).eqTrans
      ((mapTwo .nodeCode (.refl _) (.conjRight unpack)).eqTrans numbers.symmEq))

def front {q : Program 2} (h : Proof Δ (Inputs.aligned q u (push f ctx) (push x xs) (push c cs))) :
    Proof Δ (Inputs.row q u f x c) :=
  Inputs.change (Env.first _ _) (Env.first _ _) (Env.first _ _)
    (Inputs.atRow h (inside (lookupFirst _ _)))

def tailLength (h : Proof Δ (.eq (size (push f ctx)) (size (push x xs)))) :
    Proof Δ (.eq (size ctx) (size xs)) :=
  .impElim (.succInj _ _) ((sizeCons _ _).symmEq.eqTrans (h.eqTrans (sizeCons _ _)))

def behind {q : Program 2} (h : Proof Δ (Inputs.aligned q u (push f ctx) (push x xs) (push c cs)))
    (lt : Proof Δ (Inputs.inRange ctx i)) :
    Proof Δ (Inputs.atIndex q u ctx xs cs i) :=
  Inputs.change (Env.next _ _ _) (Env.next _ _ _) (Env.next _ _ _)
    (Inputs.atRow h (replaceBound (sizeCons _ _).symmEq (.refl _) (incBound lt)))

def restRows {q : Program 2} (h : Proof Δ (Inputs.aligned q u (push f ctx) (push x xs) (push c cs))) :
    Proof Δ (Inputs.aligned q u ctx xs cs) :=
  Inputs.build (tailLength (.conjLeft h)) (tailLength (.conjLeft (.conjRight h)))
    (.impIntro (behind (PRA.under _ h) assumeEq))

def accept (A : F)
    (matchAt : Proof Δ (Gate.matchesRow A f w ctx))
    (rows : Proof Δ (Context.checks N p s log w (push f ctx) (push x xs) (push c cs)))
    (checks : Proof Δ (Ledger.checks labels N p s log stack trees (push f ctx) (push x xs) (push c cs))) :
    let y := frame (base w) (indexOf w)
    Proof Δ (.conj (checked labels N p s log y (question A) x (Reframe.run y c))
      (Context.checks N p s log y (contextAt A (indexOf w)) xs cs)) := by
  let y := frame (base w) (indexOf w)
  have aligned := Context.reframe (owner A matchAt) rows
  have usable := Context.take (Inputs.change (Proof.conjLeft matchAt) (.refl _) (.refl _) (front aligned))
  have prior := Proof.conjLeft usable
  have safe := front (Proof.conjRight (Joint.guard checks))
  have sound := front (Proof.conjRight (Joint.sound checks))
  have ledger := front (State.active (Joint.book checks))
  have seen := (TreeCheck.testEq _ _ _ _ _).symmEq.eqTrans ledger
  have head : Proof Δ (checked labels N p s log y (question A) x (Reframe.run y c)) := Proof.conjIntro (Reframe.exactFrame usable)
    (Proof.conjIntro (Depth.Rebind.preserve prior ((Inspect.testEq _ _ _ _).symmEq.eqTrans safe))
      (Proof.conjIntro (Deep.reframe y prior ((Deep.testEq _ _ _).symmEq.eqTrans sound))
        (Rebind.preserve prior seen)))
  have eq := Proof.conjRight (Proof.conjRight (Proof.conjRight matchAt))
  exact .conjIntro head (castRows eq.symmEq (.refl _) (restRows aligned))

end Minimum.Reply

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
