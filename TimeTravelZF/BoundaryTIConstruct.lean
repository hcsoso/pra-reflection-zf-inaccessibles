import TimeTravelZF.BoundaryTIBuild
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

def Built.join (l : Built Δ N p s log w (quoted σ A)) (r : Built Δ N p s log w (quoted σ B)) :
    Built Δ N p s log w (quoted σ (.conj A B)) := by
  let F : Term n := joinCode 9 (quoted σ A) (quoted σ B)
  let X := evidencePair l.evidence r.evidence
  have e : Proof Δ (.eq (quoted σ (.conj A B)) F) :=
    Encode.tag 9 (Encode.join (ident _) (ident _))
  exact ⟨X,node (header F X w .zero) l.tree r.tree,
    ProofTree.relabel (.refl _) e.symmEq (.refl _) (ProofTree.combine .zero l.valid r.valid),
    Deep.combine l.deep r.deep⟩

def Built.number (t : Term n)
    (r : Built Δ N p s log (Env.extended true w t) (quoted (Aux.under σ) A)) :
    Built Δ N p s log w (quoted σ (.ex A)) := by
  let F : Term n := tagTerm 11 (quoted (Aux.under σ) A)
  let X := tagTerm 4 (Travel.pair t r.evidence)
  have e : Proof Δ (.eq (quoted σ (.ex A)) F) := Encode.tag 11 (ident _)
  exact ⟨X,node (header F X w .zero) r.tree .zero,
    ProofTree.relabel (.refl _) e.symmEq (.refl _) (ProofTree.packNumber .zero .zero r.valid),
    Deep.number (A := ArithTransfer.numeric (Aux.under σ) A) (leftField 4 t r.evidence) r.valid r.deep⟩

def filed (N p s log w f x z : Term n) :=
  row testAt (baseAt N p s log w (Env.obj w)) (tagTerm 8 f) x z

def Built.negative (h : Proof Δ (filed N p s log w (quoted σ A) x z)) :
    Built Δ N p s log w (quoted σ (.neg A)) :=
  (Built.leaf (i := 8) (by decide) h (Truth.denial w (quoted σ A) x)).cast
    (Proof.symmEq (Encode.tag 8 (ident _)))

end TimeTravelZF.Inaccessible.Induction.NumericBridge
