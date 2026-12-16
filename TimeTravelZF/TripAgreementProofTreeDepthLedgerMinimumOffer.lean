import TimeTravelZF.TripAgreementProofTreeDepthLedgerMinimum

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

namespace Minimum

def goal (A : F) : Term n :=
  tagTerm 11 (val (form (.conj A (.neg (Least.smaller A)))))

def argument (i x y : Term n) := tagTerm 4 (pair i (evidencePair x y))

def offerTree (A : F) (w i x y c d : Term n) :=
  let f := joinCode 9 (val (form A)) (neg (question A))
  let pairTree := node (header f (evidencePair x y) (frame w i) .zero) c d
  node (header (goal A) (argument i x y) w .zero) pairTree .zero

def goalEq (A : F) : Builds Δ (form (Aux.leastNumber A)) (goal A) :=
  Encode.tag 11 (Encode.ident _)

def offer (A : F)
    (yes : Proof Δ (checked labels N p s log (frame w i) (val (form A)) x c))
    (no : Proof Δ (checked labels N p s log (frame w i) (neg (question A)) y d)) :
    Proof Δ (checked labels N p s log w (goal A) (argument i x y) (offerTree A w i x y c d)) := by
  have pair₀ := ProofTree.combine .zero (Proof.conjLeft yes) (Proof.conjLeft no)
  have join := Encode.tag 9 (Encode.join (Encode.ident (Δ := Δ) (form A))
    (Encode.tag 8 (Encode.tag 11 (Encode.ident (form (lowerBody A))))))
  have body := relabel (.refl _) join.symmEq (.refl _) pair₀
  have l := Proof.conjRight yes
  have r := Proof.conjRight no
  exact .conjIntro (packNumber .zero .zero body)
    (.conjIntro (Inspect.number (Inspect.combine (.conjLeft l) (.conjLeft r)))
      (.conjIntro (Deep.number (A := .conj A (.neg (Least.smaller A))) (leftField 4 _ _) body
        (Deep.combine (.conjLeft (.conjRight l)) (.conjLeft (.conjRight r))))
        (TreeCheck.number (TreeCheck.combine (.conjRight (.conjRight l)) (.conjRight (.conjRight r))))))

def selectEq (xs i x : Term n) :
    Proof Δ (.eq (.ternary ReturnPlan.selectPlan xs i x)
      (pair (hd xs) (argument i x (Env.get xs (.unary .succ i))))) := by
  let ts : Fin 3 → Term n := Fin.cases xs (Fin.cases i (Fin.cases x Fin.elim0))
  have deps : Proof Δ (.eq (.app (.proj 0) ts) xs) := .equation (.proj 0 ts)
  have level : Proof Δ (.eq (.app (.proj 1) ts) i) := .equation (.proj 1 ts)
  have proof : Proof Δ (.eq (.app (.proj 2) ts) x) := .equation (.proj 2 ts)
  have next := (binaryComp .add _ _ ts level (numeralEquation ts 1)).eqTrans
    ((addSucc i .zero).eqTrans (mapOne .succ (addZero _)))
  have denial := binaryComp getDefault _ _ ts deps next
  have pairArg := binaryComp .nodeCode _ _ ts (numeralEquation ts 2) (binaryComp .pairCode _ _ ts proof denial)
  have arg := binaryComp .nodeCode _ _ ts (numeralEquation ts 4) (binaryComp .pairCode _ _ ts level pairArg)
  exact binaryComp .pairCode _ _ ts (unaryComp .leftCode _ ts (unaryComp .pred _ ts deps)) arg

def start (A : F) (t : Num)
    (h : Proof Δ (checked labels N p s log w (val (form (A.instN t))) x c)) :
    let k := Truth.value w t
    Proof Δ (checked labels N p s log (frame w k) (val (form A)) x
      (NumericLift.rebuild A (frame w k) x c)) :=
  inverse A (ZF.push t Signed.Term.var) (Proof.conjLeft (Env.extendEq true w _)).symmEq
    ((Library.Partial.Walk.codeEq _ _).eqTrans
      ((Library.Partial.numberInstance A t (.refl _)).eqTrans (Library.Partial.Walk.codeEq _ _).symmEq)) h
end Minimum

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
