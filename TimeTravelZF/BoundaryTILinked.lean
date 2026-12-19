import TimeTravelZF.BoundaryTIAtomic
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

def quoted (σ : Nat → Num) (A : Signed.Formula) : Term n :=
  val (form (ArithTransfer.numeric σ A))

structure Linked (Δ : List (Formula n)) (N p s log u f x c w : Term n)
    (σ : Nat → Num) (A : Signed.Formula) where
  tree : Proof Δ (ProofTree.valid N p s log u f x c)
  deep : Proof Δ (Deep.ok c)
  link : Proof Δ (agreement u w f (quoted σ A))

def Linked.atom (t : Linked Δ N p s log u f x c w σ (.atom D))
    (h : Matches Δ w σ xs D.arity) : Proof Δ (NumberTerms.atom xs D) :=
  readLinked h t.tree t.deep t.link

def Linked.split (t : Linked Δ N p s log u (joinCode 9 f g) x c w σ (.conj A B)) :
    Linked Δ N p s log u f (lhs x) (lhs c) w σ A ×
      Linked Δ N p s log u g (rhs x) (rhs c) w σ B := by
  have e : Proof Δ (.eq (quoted σ (.conj A B)) (joinCode 9 (quoted σ A) (quoted σ B))) :=
    Encode.tag 9 (Encode.join (ident _) (ident _))
  have link := ProofTree.arithmeticPair (y := u) (v := w) (a := f) (b := g)
    (f := quoted σ A) (g := quoted σ B)
    (t.link.eqTrans (mapTwo (Partial.Walk.run true) e (.refl _)))
  have tree := Proof.conjRight (ProofTree.split (d := Travel.pair f g) t.tree)
  have deep := Deep.split (f := Travel.pair f g) t.tree t.deep
  exact (⟨ProofTree.relabel (.refl _) (pairFields.left _ _) (.refl _) (.conjLeft tree),
      .conjLeft deep,.conjLeft link⟩,
    ⟨ProofTree.relabel (.refl _) (pairFields.right _ _) (.refl _) (.conjRight tree),
      .conjRight deep,.conjRight link⟩)

def Linked.unpack (t : Linked Δ N p s log u (tagTerm 11 f) x c w σ (.ex A)) :
    Linked Δ N p s log (Env.extended true u (lhs x)) f (rhs x) (lhs c)
      (Env.extended true w (lhs x)) (Aux.under σ) A := by
  have e : Proof Δ (.eq (quoted σ (.ex A)) (tagTerm 11 (quoted (Aux.under σ) A))) :=
    Encode.tag 11 (ident _)
  exact ⟨.conjRight (ProofTree.number t.tree),Deep.unpackNumber t.tree t.deep,
    Fusion.Form.openBoth (lhs x) (t.link.eqTrans (mapTwo (Partial.Walk.run true) e (.refl _)))⟩

end TimeTravelZF.Inaccessible.Induction.NumericBridge
