import TimeTravelZF.BoundaryTIInitialCall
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

/-- A concrete evidence term and proof tree at the sender's own frame. -/
structure Built (Δ : List (Formula n)) (N p s log w f : Term n) where
  evidence : Term n
  tree : Term n
  valid : Proof Δ (ProofTree.valid N p s log w f evidence tree)
  deep : Proof Δ (Deep.ok tree)

def Built.cast (r : Built Δ N p s log w f) (e : Proof Δ (.eq f g)) :
    Built Δ N p s log w g :=
  ⟨r.evidence,r.tree,ProofTree.relabel (.refl _) e (.refl _) r.valid,r.deep⟩

def Built.leaf (lt : i < 9)
    (filed : Proof Δ (row testAt (baseAt N p s log w (Env.obj w)) (tagTerm i f) x z))
    (yes : Proof Δ (Truth.entry w (tagTerm i f) x)) :
    Built Δ N p s log w (tagTerm i f) :=
  ⟨x,node (header (tagTerm i f) x w z) .zero .zero,
    ProofTree.leaf filed (.conjIntro (inactive (by omega))
      (.conjIntro (inactive (by omega)) (inactive (by omega)))),Deep.leaf lt yes⟩

def Built.test (lt : i < 8) (e : Proof Δ (.eq g (tagTerm i f)))
    (h : Proof Δ (Truth.holds w g)) : Built Δ N p s log w g :=
  (Built.leaf (x := .zero) (z := .zero) (f := f) (i := i) (by omega)
    (positive (by omega)) (.conjIntro
      (Truth.change (mapTwo (Partial.Walk.run true) e (.refl _)) h)
      (inactive (by omega)))).cast e.symmEq

def Built.atomic (h : Matches Δ w σ xs D.arity) (yes : Proof Δ (NumberTerms.atom xs D)) :
    Built Δ N p s log w (quoted σ (.atom D)) := by
  have t := give h yes
  cases D with
  | eq a b =>
    exact Built.test (i := 6) (by decide)
      (Encode.tag 6 (Encode.join (ident (num (subTerm σ a))) (ident (num (subTerm σ b))))) t
  | lt a b =>
    exact Built.test (i := 7) (by decide)
      (Encode.tag 7 (Encode.join (ident (num (subTerm σ a))) (ident (num (subTerm σ b))))) t

end TimeTravelZF.Inaccessible.Induction.NumericBridge
