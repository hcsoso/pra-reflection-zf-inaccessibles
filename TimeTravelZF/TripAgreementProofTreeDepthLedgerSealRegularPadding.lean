import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealFullSetCases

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

def pads (x k : Term n) := Term.binary RegularPlan.copies k (Birth.action x .one)
def history (g x k : Term n) := Term.binary Batch.extend g (pads x k)
def execute (N s x k : Term n) := Term.ternary Batch.runBlock N (.unary .succ s) (pads x k)
def stage (N s x k : Term n) := Term.unary .pred (execute N s x k)

def nilRun (N s x : Term n) : Proof Δ (.eq (execute N s x .zero) (.unary .succ s)) :=
  (mapThree Batch.runBlock (.refl _) (.refl _) (Numeric.copiesZero _)).eqTrans (runNil _ _)

def nilHistory (g x : Term n) : Proof Δ (.eq (history g x .zero) g) :=
  (mapTwo Batch.extend (.refl _) (Numeric.copiesZero _)).eqTrans (extendNil _)

def nextHistory (g x k : Term n) :
    Proof Δ (.eq (history g x (.unary .succ k)) (push (Birth.action x .one) (history g x k))) :=
  (mapTwo Batch.extend (.refl _) (Numeric.copiesNext _ _)).eqTrans (extendCons _ _ _)

def nextRun (prior : Proof Δ (.eq (execute N s x k) (.unary .succ t)))
    (can : Birth.DrawReady Δ t x) :
    Proof Δ (.eq (execute N s x (.unary .succ k)) (.unary .succ (output N t x .one))) :=
  (mapThree Batch.runBlock (.refl _) (.refl _) (Numeric.copiesNext _ _)).eqTrans
    ((runCons _ _ _ _).eqTrans ((mapThree tick (.refl _) prior (.refl _)).eqTrans
      ((Birth.step _ _ _ _).eqTrans (Birth.execute N can (.succNotZero .zero)))))

def tracked (N h t x : Term n) :=
  Formula.conj (Anchor.valid N h t) (.eq (Anchor.index t h) x)

theorem free (N h t x : Term n) : QuantifierFree (tracked N h t x) :=
  .conj (.conj (.eq _ _) (.conj (.eq _ _) (.conj
    (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))) (.conj (.eq _ _) (.eq _ _))))) (.eq _ _)

def args (N h t x : Term n) : Fin 4 → Term n :=
  Fin.cases N (Fin.cases h (Fin.cases t (Fin.cases x Fin.elim0)))

def schema : Formula 4 := tracked (.var 0) (.var 1) (.var 2) (.var 3)
theorem substituted (N h t x : Term n) :
    schema.subst (args N h t x) = tracked N h t x := by
  simp only [schema,tracked,Anchor.valid,Anchor.track,Anchor.index,Anchor.initial,Anchor.span,Anchor.total,Anchor.point,boundedEdge,Internal.lower,mem,Travel.slot,count,size,dots,Birth.below,diagram,fst,snd,pair,plus,Formula.subst,Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero,Term.numeral,Term.subst]
  rfl

def cast (eh : Proof Δ (.eq h g)) (et : Proof Δ (.eq t s))
    (ok : Proof Δ (tracked N h t x)) : Proof Δ (tracked N g s x) := by
  rw [← substituted] at ok ⊢
  exact Annotation.transport (A := schema) (free _ _ _ _)
    (consEq (.refl _) (consEq eh (consEq et (consEq (.refl _) (fun i => Fin.elim0 i))))) ok

def ready (ok : Proof Δ (tracked N h t x)) (room : Proof Δ (Reindex.room t)) :
    Birth.DrawReady Δ t x := by
  have base := fromTrack (Proof.conjRight (Proof.conjLeft ok))
  exact Above.ready ⟨shiftEdge (.conjRight ok) (.refl _) base.edge,base.top,base.roof⟩ room

def stay (l : Term n) (ok : Proof Δ (tracked N h t x)) (can : Birth.DrawReady Δ t y)
    (pos : Proof Δ (nonzeroTerm l)) :
    Proof Δ (tracked N (push (Birth.action y l) h) (output N t y l) x) :=
  .conjIntro (Anchor.nextDraw (.conjLeft ok) can pos)
    ((Anchor.readAt (Anchor.drawWidth N y l (.conjLeft (.conjRight (.conjLeft ok))))).eqTrans (.conjRight ok))

end Seal.Regular
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
