import TimeTravelZF.BoundaryTISend
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.NumericBridge
open Arithmetic Arithmetic.Program PRLogic PRA Aux
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal TreeScan Library Library.Encode Source.Quote
open TreeScan.Travel.Agreement.ProofTree.Depth
variable {n : Nat} {Δ : List (Formula n)} {w x y : Term n}
  {xs : List (Term n)} {σ : Nat → Num} {d : Nat} {D : Signed.Atom}
open TreeScan.Travel TreeScan.Travel.Agreement Script.Scan Lowering
open Inputs.Archive.Links.Cert.Vault.Correspondence (agreement)
variable {N p s log f g c u a b : Term n} {A B : Signed.Formula}
open Inputs.Archive Inputs.Archive.Links
open Inputs ProofTree
open Cert (header)
open Track.Batch (baseAt testAt)
variable {z : Term n} {i : Nat}

/-- Both output terms are generated from the syntax and the numerical
inputs before any proof of their correctness is supplied. -/
structure Output (n : Nat) where
  value : Term n
  tree : Term n

def emit (dir : Directory n) (w : Term n) (σ : Nat → Num) (z : Term n) (i : Nat)
    (A : Signed.Formula) : Output n :=
  match A with
  | .atom (.eq a b) =>
    let F : Term n := joinCode 6 (val (num (subTerm σ a))) (val (num (subTerm σ b)))
    ⟨.zero,node (header F .zero w .zero) .zero .zero⟩
  | .atom (.lt a b) =>
    let F : Term n := joinCode 7 (val (num (subTerm σ a))) (val (num (subTerm σ b)))
    ⟨.zero,node (header F .zero w .zero) .zero .zero⟩
  | .neg B =>
    let F : Term n := tagTerm 8 (quoted σ B)
    let r := dir (i+3)
    ⟨r.1,node (header F r.1 w r.2) .zero .zero⟩
  | .conj B C =>
    let l := emit dir w σ (fst z) (i+2) B
    let r := emit dir w σ (snd z) (i+2+(Answers.table B).length) C
    let F : Term n := joinCode 9 (quoted σ B) (quoted σ C)
    let X := evidencePair l.value r.value
    ⟨X,node (header F X w .zero) l.tree r.tree⟩
  | .ex B =>
    let r := emit dir (Env.extended true w (fst z)) (Aux.under σ) (snd z) (i+2) B
    let F : Term n := tagTerm 11 (quoted (Aux.under σ) B)
    let X := tagTerm 4 (Travel.pair (fst z) r.value)
    ⟨X,node (header F X w .zero) r.tree .zero⟩
termination_by structural A

def Output.correct (N p s log w f : Term n) (out : Output n) :=
  Formula.conj (ProofTree.valid N p s log w f out.value out.tree) (Deep.ok out.tree)

def Output.build {out : Output n} (h : Proof Δ (out.correct N p s log w f)) :
    Built Δ N p s log w f := ⟨out.value,out.tree,.conjLeft h,.conjRight h⟩

def Built.correct (d : Built Δ N p s log w f) :
    Proof Δ (Output.correct N p s log w f ⟨d.evidence,d.tree⟩) := .conjIntro d.valid d.deep

end TimeTravelZF.Inaccessible.Induction.NumericBridge
