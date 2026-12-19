import TimeTravelZF.BoundaryTILinked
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

structure Checked (Δ : List (Formula n)) (N p s log u f x c w : Term n)
    (σ : Nat → Num) (A : Signed.Formula) extends Linked Δ N p s log u f x c w σ A where
  shape : Proof Δ (compatible f (quoted σ A))

def Checked.cast (t : Checked Δ N p s log u f x c w σ A) (e : Proof Δ (.eq f g)) :
    Checked Δ N p s log u g x c w σ A where
  tree := ProofTree.relabel (.refl _) e (.refl _) t.tree
  deep := t.deep
  link := (mapTwo (Partial.Walk.run true) e.symmEq (.refl _)).eqTrans t.link
  shape := Links.join (Links.formulaEq e.symmEq) t.shape

def Checked.both (t : Checked Δ N p s log u f x c w σ (.conj A B)) :
    Checked Δ N p s log u (lhs f) (lhs x) (lhs c) w σ A ×
      Checked Δ N p s log u (rhs f) (rhs x) (rhs c) w σ B := by
  have e : Proof Δ (.eq (quoted σ (.conj A B)) (joinCode 9 (quoted σ A) (quoted σ B))) :=
    Encode.tag 9 (Encode.join (ident _) (ident _))
  have raw := Links.join t.shape (Links.formulaEq e)
  have eq := Cert.exposePair (Inspect.expose (j := 9) raw)
  have shape := Cert.ordered (Links.join (Links.formulaEq eq.symmEq) raw)
  have kids := (t.cast eq).toLinked.split
  exact (⟨kids.1,.conjLeft shape⟩,⟨kids.2,.conjRight shape⟩)

def Checked.child (t : Checked Δ N p s log u f x c w σ (.ex A)) :
    Checked Δ N p s log (Env.extended true u (lhs x)) (tl f) (rhs x) (lhs c)
      (Env.extended true w (lhs x)) (Aux.under σ) A := by
  have e : Proof Δ (.eq (quoted σ (.ex A)) (tagTerm 11 (quoted (Aux.under σ) A))) :=
    Encode.tag 11 (ident _)
  have raw := Links.join t.shape (Links.formulaEq e)
  have eq := Cert.Transport.numberTag (Inspect.expose raw)
  exact ⟨(t.cast eq).toLinked.unpack,
    Signature.unbindNumber (Links.join (Links.formulaEq eq.symmEq) raw)⟩

end TimeTravelZF.Inaccessible.Induction.NumericBridge
