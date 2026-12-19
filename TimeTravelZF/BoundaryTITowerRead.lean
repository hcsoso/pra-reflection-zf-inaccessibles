import TimeTravelZF.BoundaryTITowerProof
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
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy
open Ledger
variable {k : Nat} {tab board bound labels : Term n}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply (snapshot)
namespace Tower

structure Site (n : Nat) where
  level : Nat
  budget : Term n
  table : Term n
  pages : Term n
  board : Term n
  log : Term n
  bound : Term n

variable {G : Site n}

structure Checked (Δ : List (Formula n)) (G : Site n) (u f x c w : Term n)
    (σ : Nat → Num) (A : Signed.Formula) where
  tree : Proof Δ (Nested.archived G.level G.budget G.table G.pages G.board G.log G.bound u f x c)
  deep : Proof Δ (Deep.ok c)
  link : Proof Δ (agreement u w f (quoted σ A))
  shape : Proof Δ (compatible f (quoted σ A))

def Checked.atom (t : Checked Δ G u f x c w σ (.atom D)) (h : Matches Δ w σ xs D.arity) :
    Proof Δ (NumberTerms.atom xs D) :=
  NumericBridge.read h (Truth.change t.link
    (.conjLeft (.conjLeft (Nested.Right.ArithmeticCopy.read t.tree t.deep))))

def Checked.cast (t : Checked Δ G u f x c w σ A) (e : Proof Δ (.eq f g)) :
    Checked Δ G u g x c w σ A where
  tree := Parametric.relabel (.refl _) e (.refl _) t.tree
  deep := t.deep
  link := (mapTwo (Partial.Walk.run true) e.symmEq (.refl _)).eqTrans t.link
  shape := Links.join (Links.formulaEq e.symmEq) t.shape

def Checked.both (t : Checked Δ G u f x c w σ (.conj A B)) :
    Checked Δ G u (lhs f) (lhs x) (lhs c) w σ A ×
      Checked Δ G u (rhs f) (rhs x) (rhs c) w σ B := by
  have e : Proof Δ (.eq (quoted σ (.conj A B)) (joinCode 9 (quoted σ A) (quoted σ B))) :=
    Encode.tag 9 (Encode.join (ident _) (ident _))
  have raw := Links.join t.shape (Links.formulaEq e)
  have eq := Cert.exposePair (Inspect.expose (j := 9) raw)
  have shape := Cert.ordered (Links.join (Links.formulaEq eq.symmEq) raw)
  let v := t.cast eq
  have tree := Proof.conjRight (Parametric.split (d := Travel.pair (lhs f) (rhs f)) v.tree)
  have deep := LeastDeep.split (f := Travel.pair (lhs f) (rhs f)) v.tree v.deep
  have links := ProofTree.arithmeticPair (y := u) (v := w) (a := lhs f) (b := rhs f)
    (f := quoted σ A) (g := quoted σ B)
    (v.link.eqTrans (mapTwo (Partial.Walk.run true) e (.refl _)))
  exact (⟨Parametric.relabel (.refl _) (pairFields.left _ _) (.refl _) (.conjLeft tree),
    .conjLeft deep,.conjLeft links,.conjLeft shape⟩,
    ⟨Parametric.relabel (.refl _) (pairFields.right _ _) (.refl _) (.conjRight tree),
    .conjRight deep,.conjRight links,.conjRight shape⟩)

def Checked.child (t : Checked Δ G u f x c w σ (.ex A)) :
    Checked Δ G (Env.extended true u (lhs x)) (tl f) (rhs x) (lhs c)
      (Env.extended true w (lhs x)) (Aux.under σ) A := by
  have e : Proof Δ (.eq (quoted σ (.ex A)) (tagTerm 11 (quoted (Aux.under σ) A))) :=
    Encode.tag 11 (ident _)
  have raw := Links.join t.shape (Links.formulaEq e)
  have eq := Cert.Transport.numberTag (Inspect.expose raw)
  let v := t.cast eq
  exact ⟨.conjRight (Parametric.number v.tree),LeastDeep.unpackNumber v.tree v.deep,
    Fusion.Form.openBoth (lhs x) (v.link.eqTrans (mapTwo (Partial.Walk.run true) e (.refl _))),
    Signature.unbindNumber (Links.join (Links.formulaEq eq.symmEq) raw)⟩

end Tower

end TimeTravelZF.Inaccessible.Induction.NumericBridge
