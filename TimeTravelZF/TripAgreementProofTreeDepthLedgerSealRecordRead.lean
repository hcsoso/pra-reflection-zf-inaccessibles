import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealRecord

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

namespace Seal.Records
variable {tape bound more : Term n}
open Path.Copy (L)

def raw : Formula 12 := atTick (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) (.var 11)
def args (labels tape N p s log k u w f x c : Term n) : Fin 12 → Term n :=
  Fin.cases labels (Fin.cases tape (Fin.cases N (Fin.cases p (Fin.cases s (Fin.cases log (Fin.cases k (Fin.cases u (Fin.cases w (Fin.cases f (Fin.cases x (Fin.cases c (Fin.elim0))))))))))))

set_option maxHeartbeats 1000000 in
theorem rawFree : QuantifierFree raw := by
  repeat' first | apply QuantifierFree.conj | exact .eq _ _

set_option maxHeartbeats 1800000 in
theorem rawInst (labels tape N p s log k u w f x c : Term n) :
    raw.subst (args labels tape N p s log k u w f x c) = atTick labels tape N p s log k u w f x c := by
  simp only [raw,atTick,Body.holds,Context.checks,Context.base,ProofTree.config,Inspect.aligned,
    Deep.ok,Deep.value,TreeCheck.aligned,Physical.aligned,Tree.aligned,Inputs.aligned,Inputs.passes,
    Inputs.bad,bundle,Travel.slot,view,fst,pair,push,size,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one,Term.subst]
  all_goals rfl

def change {k' u' w' f' x' c' : Term n}
    (K : Proof Δ (.eq k k')) (U : Proof Δ (.eq u u')) (W : Proof Δ (.eq w w'))
    (F : Proof Δ (.eq f f')) (X : Proof Δ (.eq x x')) (C : Proof Δ (.eq c c'))
    (h : Proof Δ (atTick labels tape N p s log k u w f x c)) :
    Proof Δ (atTick labels tape N p s log k' u' w' f' x' c') := by
  rw [← rawInst] at h ⊢
  refine Annotation.transport rawFree ?_ h
  exact consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq K (consEq U (consEq W (consEq F (consEq X (consEq C (fun i => Fin.elim0 i))))))))))))

def store (h : Proof Δ (atTick labels tape N p s log k u w f x c)) :
    Proof Δ (row labels tape N p s log (record k (payload i j x) (body u w f c))) := by
  have eq := tailEq (Δ := Δ) (.numeral 1) (pair k (pair (payload i j x) (body u w f c)))
  have rest := Annotation.tail eq
  have data := Annotation.head rest
  have block := Annotation.tail rest
  have frame := Annotation.tail block
  have arg := Annotation.tail frame
  exact .impIntro (PRA.under _ (change (Annotation.head eq).symmEq (Annotation.head block).symmEq
    (Annotation.head frame).symmEq (Annotation.head arg).symmEq
    (Annotation.tail (Annotation.tail data)).symmEq (Annotation.tail arg).symmEq h))

def fetch (old : Proof Δ (valid labels tape N p s log)) (hit : Proof Δ (ticket tape bound k x)) :
    let b := content tape k
    Proof Δ (atTick labels tape N p s log k (fst b) (fst (snd b)) (fst (snd (snd b)))
      (snd (snd x)) (snd (snd (snd b)))) := by
  have lookup := decode (Entries.get old (Proof.conjRight hit))
  have prior := Proof.impElim lookup (nodeLive _ _)
  have eq := tailEq (Δ := Δ) (.numeral 1) (pair k (pair x (content tape k)))
  have rest := Annotation.tail eq
  have block := Annotation.tail rest
  have frame := mapOne .rightCode block
  have arg := mapOne .rightCode frame
  exact change (Annotation.head eq) (mapOne .leftCode block) (mapOne .leftCode frame)
    (mapOne .leftCode arg) (mapOne .rightCode (mapOne .rightCode (Annotation.head rest)))
    (mapOne .rightCode arg) prior

end Seal.Records
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
