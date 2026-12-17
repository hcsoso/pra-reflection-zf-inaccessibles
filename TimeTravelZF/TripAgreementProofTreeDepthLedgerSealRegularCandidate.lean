import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealRegularRun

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

def candidate (s y k : Term n) :=
  Formula.conj (Internal.lower (count s) (.unary .succ y))
    (.conj (pinGuard s y (pin s)) (.imp (nonzeroTerm k) (nonzeroTerm (ceilingsAt s y))))

theorem candidateFree (s y k : Term n) : QuantifierFree (candidate s y k) :=
  .conj (.eq _ _) (.conj (.imp (.imp (.eq _ _) .falsum)
    (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))))
    (.imp (.imp (.eq _ _) .falsum) (.imp (.eq _ _) .falsum)))

def candidateArgs (s y k : Term n) : Fin 3 → Term n :=
  Fin.cases s (Fin.cases y (Fin.cases k Fin.elim0))

def candidateSchema : Formula 3 := candidate (.var 0) (.var 1) (.var 2)

theorem candidateSub (s y k : Term n) :
    candidateSchema.subst (candidateArgs s y k) = candidate s y k := by
  simp only [candidateSchema,candidate,pinGuard,Birth.pin,controls,ceilingsAt,nonzeroTerm,
    Formula.neg,boundedEdge,Internal.lower,mem,count,size,dots,Birth.below,diagram,fst,snd,pair,Formula.subst,Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero,Term.subst]
  rfl

def relocate (e : Proof Δ (.eq t s)) (old : Proof Δ (candidate s y k)) :
    Proof Δ (candidate t y k) := by
  rw [← candidateSub] at old ⊢
  exact Annotation.transport (A := candidateSchema) (candidateFree _ _ _)
    (consEq e.symmEq (consEq (.refl _) (consEq (.refl _) (fun i => Fin.elim0 i)))) old

def keepGuard (N x : Term n) (room : Proof Δ (Reindex.room s))
    (h : Proof Δ (pinGuard s y (pin s))) :
    Proof Δ (pinGuard (output N s x .one) y (pin (output N s x .one))) := by
  have e := (mapOne .rightCode (Birth.decrement N x .one (Birth.notLast room))).eqTrans
    (pairFields.right _ _)
  let P := nonzeroTerm (pin (output N s x .one))
  have edge := Proof.impElim (PRA.under P h) (liveEq (PRA.under P e) (branchAssumption P))
  exact .impIntro (TriggerDraw.shiftEdge (.refl _) (mapOne .pred (PRA.under P e.symmEq))
    (Birth.stable _ _ _ edge))

def keepCandidate (N x : Term n) (room : Proof Δ (Reindex.room s))
    (h : Proof Δ (candidate s y k)) :
    Proof Δ (candidate (output N s x .one) y (.unary .succ k)) :=
  .conjIntro (Birth.outputBase _ _ _ (.conjLeft h))
    (.conjIntro (keepGuard N x room (.conjLeft (.conjRight h)))
      (.impIntro (PRA.under _ (Birth.outputCeiling _ _ (.succNotZero .zero) (.conjLeft h)))))

def carries (N g s x y k : Term n) :=
  Formula.imp (tracked N g s x) (.imp (candidate s y .zero)
    (.imp (Internal.lower (amount s) (.unary .succ k)) (candidate (stage N s x k) y k)))

def first (N g s x y : Term n) : Proof Δ (carries N g s x y .zero) :=
  .impIntro (.impIntro (.impIntro (relocate
    ((mapOne .pred (nilRun N s x)).eqTrans (predSucc _)) (PRA.under _ (branchAssumption _)))))

def carryStep (old : Proof Δ (carries N g s x y k)) :
    Proof Δ (carries N g s x y (.unary .succ k)) := by
  let P := tracked N g s x
  let Q := candidate s y .zero
  let B := Internal.lower (amount s) (.unary .succ (.unary .succ k))
  have st := PRA.under B (PRA.under Q (branchAssumption (Δ := Δ) P))
  have cap := withinPrev (branchAssumption (Δ := Q :: P :: Δ) B)
  have h := Proof.impElim (Proof.impElim (run N g s x k) st) cap
  have prior := Proof.impElim (Proof.impElim (Proof.impElim
    (PRA.under B (PRA.under Q (PRA.under P old))) st) (PRA.under B (branchAssumption Q))) cap
  have room := enough (branchAssumption B) (Proof.conjLeft (Proof.conjRight (Proof.conjRight h)))
  have can := ready (Proof.conjLeft (Proof.conjRight h)) room
  have next := nextRun (Proof.conjLeft h) can
  exact .impIntro (.impIntro (.impIntro (relocate
    ((mapOne .pred next).eqTrans (predSucc _)) (keepCandidate N x room prior))))

end Seal.Regular
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
