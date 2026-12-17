import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealRegularAdmit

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

def matrix : Term n := joinCode 9 (joinCode 1 .zero .one) (joinCode 1 .zero (.numeral 2))

def questionEq : Proof Δ (.eq question (tagTerm 10 matrix)) :=
  Encode.tag 10 (Encode.tag 9 (Encode.join
    (Encode.tag 1 (Encode.join Encode.zero (numeralEquation Encode.args 1)))
    (Encode.tag 1 (Encode.join Encode.zero (numeralEquation Encode.args 2)))))

def literal (h : Proof Δ (verified labels N p s log w (joinCode 1 i j) x c)) :
    Proof Δ (boundedEdge s (Facts.pt w i) (Facts.pt w j)) := by
  have data := Physical.read (Proof.conjLeft (Proof.conjLeft h)) (Proof.conjRight h)
  have root := Physical.reindex (mapTwo getDefault (Proof.refl (Env.obj w)) (leftField 1 i j))
    (mapTwo getDefault (.refl _) (rightField 1 i j)) (Proof.conjLeft data)
  exact .impElim (.conjLeft (.conjRight root)) (headEq _ _)

def points (x : Term n) (reps : Proof Δ (.eq (Env.obj w) (push a (push y .zero)))) :
    let v := Env.extended false w x
    Proof Δ (.conj (.eq (Facts.pt v .zero) x)
      (.conj (.eq (Facts.pt v .one) a) (.eq (Facts.pt v (.numeral 2)) y))) := by
  have env := (Proof.conjLeft (Env.extendEq (Δ := Δ) false w x)).eqTrans
    (mapTwo .nodeCode (.refl x) reps)
  exact .conjIntro ((mapTwo getDefault env (.refl _)).eqTrans (Env.first _ _))
    (.conjIntro ((mapTwo getDefault env (.refl _)).eqTrans
      ((Env.next _ _ .zero).eqTrans (Env.first _ _)))
      ((mapTwo getDefault env (.refl _)).eqTrans
        ((Env.next _ _ .one).eqTrans ((Env.next _ _ .zero).eqTrans (Env.first _ _)))))

def edges (reps : Proof Δ (.eq (Env.obj w) (push a (push y .zero))))
    (h : Proof Δ (verified labels N p s log w (tagTerm 10 matrix) x c)) :
    Proof Δ (.conj (boundedEdge s (lhs x) a) (boundedEdge s (lhs x) y)) := by
  have body := Proof.conjRight (Proof.conjRight (SetLog.unpack h))
  have both := Proof.conjRight (SetLog.separate body)
  have eq := points (lhs x) reps
  exact .conjIntro (shiftEdge (.conjLeft eq) (.conjLeft (.conjRight eq)) (literal (.conjLeft both)))
    (shiftEdge (.conjLeft eq) (.conjRight (.conjRight eq)) (literal (.conjRight both)))

end Seal.Regular
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
