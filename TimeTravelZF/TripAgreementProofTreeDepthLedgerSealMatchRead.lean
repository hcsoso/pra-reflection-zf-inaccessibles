import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealMatchTest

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

namespace Seal.Match
open Support.Check.Origin (insMatrix label)

variable {tape bound e ps : Term n}

def raw : Formula 7 := atPage (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)
def args (labels N u i j w f : Term n) : Fin 7 → Term n :=
  Fin.cases labels (Fin.cases N (Fin.cases u (Fin.cases i (Fin.cases j
    (Fin.cases w (Fin.cases f Fin.elim0))))))

theorem rawFree : QuantifierFree raw := by
  repeat' first | apply QuantifierFree.conj | exact .eq _ _

set_option maxHeartbeats 1200000 in
theorem rawInst (labels N u i j w f : Term n) :
    raw.subst (args labels N u i j w f) = atPage labels N u i j w f := by
  simp only [raw,atPage,index,sourceCode,arguments,Travel.stamp,Travel.slot,Support.point,Travel.dot,
    Env.get,Env.live,Env.peak,Env.obj,Env.nums,Support.Check.Origin.label,insMatrix,validAt,width,pastDown,mem,
    Internal.lower,indices,lhs,rhs,tl,fst,snd,pair,push,tagTerm,size,Formula.subst,
    Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one,Term.numeral,Term.subst]
  all_goals rfl

def change {u' i' j' w' f' : Term n}
    (U : Proof Δ (.eq u u')) (I : Proof Δ (.eq i i')) (J : Proof Δ (.eq j j'))
    (W : Proof Δ (.eq w w')) (F : Proof Δ (.eq f f'))
    (h : Proof Δ (atPage labels N u i j w f)) :
    Proof Δ (atPage labels N u' i' j' w' f') := by
  rw [← rawInst] at h ⊢
  refine Annotation.transport rawFree ?_ h
  exact consEq (.refl _) (consEq (.refl _) (consEq U (consEq I (consEq J
    (consEq W (consEq F (fun i => Fin.elim0 i)))))))

def store (h : Proof Δ (atPage labels N u i j w f)) :
    Proof Δ (row labels N (record k (payload i j x) (Records.body u w f c))) := by
  have eq := tailEq (Δ := Δ) (.numeral 1) (pair k (pair (payload i j x) (Records.body u w f c)))
  have rest := Annotation.tail eq
  have data := Annotation.head rest
  have block := Annotation.tail rest
  have frame := Annotation.tail block
  exact .impIntro (PRA.under _ (change (Annotation.head block).symmEq (Annotation.head data).symmEq
    (Annotation.head (Annotation.tail data)).symmEq (Annotation.head frame).symmEq
    (Annotation.head (Annotation.tail frame)).symmEq h))

open Records (savedPage savedFrame savedFormula)
def fetch (old : Proof Δ (valid labels tape N)) (h : Proof Δ (check s tape bound x y e)) :
    Proof Δ (atPage labels N (savedPage s tape e) (member e) (pivot e)
      (savedFrame s tape e) (savedFormula s tape e)) := by
  have hit := Proof.conjRight (Proof.conjRight (Proof.conjRight h))
  have lookup := decode (Entries.get old (Proof.conjRight hit))
  have prior := Proof.impElim lookup (nodeLive _ _)
  have eq := tailEq (Δ := Δ) (.numeral 1)
    (pair (Records.tick s e) (pair (snd (rhs e)) (content tape (Records.tick s e))))
  have rest := Annotation.tail eq
  have data := Annotation.head rest
  have block := Annotation.tail rest
  have frame := mapOne .rightCode block
  exact change (mapOne .leftCode block) (mapOne .leftCode data)
    (mapOne .leftCode (mapOne .rightCode data)) (mapOne .leftCode frame)
    (mapOne .leftCode (mapOne .rightCode frame)) prior

end Seal.Match
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
