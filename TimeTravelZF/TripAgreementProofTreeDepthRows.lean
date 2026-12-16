import TimeTravelZF.TripAgreementProofTreeDepthShift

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

open Cert.Vault (fieldsAt supplies graphRead)
namespace Row

def var0 : Term n := tagTerm 0 .zero
def atZero (b : Term n) := joinCode 5 var0 b
def below (a : Term n) := joinCode 7 var0 (.unary liftNumber a)
def tail (x : Term n) := tl (tl x)
def level (x : Term n) := size (tl (tail x))
def chain (x : Term n) := tagTerm 1 (tail x)

def value (strict : Bool) (x : Term n) :
    Proof Δ (.eq (.unary (rowValue strict) x)
      (tagTerm 4 (pair (level x) (if strict then evidencePair (tagTerm 0 .zero) (chain x) else chain x)))) := by
  let ys : Fin 1 → Term n := Fin.cases x Fin.elim0
  have e : Proof Δ (.eq (.app (.proj 0) ys) x) := .equation (.proj 0 _)
  have t := moreEq (moreEq e)
  have len := unaryComp Lists.size _ ys (moreEq t)
  cases strict
  · exact fixedEq 4 (binaryComp .pairCode _ _ ys len (fixedEq 1 t))
  · exact fixedEq 4 (binaryComp .pairCode _ _ ys len (fixedEq 2
      (binaryComp .pairCode _ _ ys (fixedEq 0 (numeralEquation ys 0)) (fixedEq 1 t))))

def bankTree (w b x : Term n) :=
  let v := Env.extended true w (level x)
  let f := atZero b
  let arg := tagTerm 4 (pair (level x) (chain x))
  node (header (tagTerm 11 f) arg w .zero) (atom v f (chain x)) .zero

def downTree (w b a x : Term n) :=
  let v := Env.extended true w (level x)
  let u := tagTerm 0 (.zero : Term n)
  let f := joinCode 9 (below a) (atZero b)
  let arg := tagTerm 4 (pair (level x) (evidencePair u (chain x)))
  let c := pairProof v (below a) (atZero b) u (chain x) (atom v (below a) u) (atom v (atZero b) (chain x))
  node (header (tagTerm 11 f) arg w .zero) c .zero

def positiveLeaf {q : Nat} (lt : q < 8) :
    Proof Δ (valid N p s log w (tagTerm q f) x (atom w (tagTerm q f) x)) :=
  leaf (positive (by omega)) (.conjIntro (inactive (by omega))
    (.conjIntro (inactive (by omega)) (inactive (by omega))))

def bankValid (x : Term n) :
    Proof Δ (Context.usable N p s log w (tagTerm 11 (atZero b))
      (.unary (rowValue false) x) (bankTree w b x)) :=
  Context.useExact (relabel (.refl _) (.refl _) (value false x).symmEq
    (packNumber .zero .zero (positiveLeaf (q := 5) (by decide))))

def downValid (x : Term n) :
    Proof Δ (Context.usable N p s log w (tagTerm 11 (joinCode 9 (below a) (atZero b)))
      (.unary (rowValue true) x) (downTree w b a x)) :=
  Context.useExact (relabel (.refl _) (.refl _) (value true x).symmEq
    (packNumber .zero .zero (combine .zero (positiveLeaf (q := 7) (by decide))
      (positiveLeaf (q := 5) (by decide)))))
end Row
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
