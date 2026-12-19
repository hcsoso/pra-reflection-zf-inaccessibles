import TimeTravelZF.BoundaryTIGuards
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

def files (k : Nat) (N tab p board s log bound : Term n) (dir : Directory n) :
    Term n → (Nat → Num) → Term n → Nat → Signed.Formula → Formula n
  | _, _, _, _, .atom _ => .eq .zero .zero
  | w, σ, _, i, .neg B =>
    Inputs.row (Nested.test k) (Nested.config N tab p board s log bound w (Env.obj w))
      (tagTerm 8 (quoted σ B)) (dir (i+3)).1 (dir (i+3)).2
  | w, σ, z, i, .conj B C =>
    .conj (files k N tab p board s log bound dir w σ (fst z) (i+2) B)
      (files k N tab p board s log bound dir w σ (snd z) (i+2+(Answers.table B).length) C)
  | w, σ, z, i, .ex B =>
    files k N tab p board s log bound dir (Env.extended true w (fst z))
      (Aux.under σ) (snd z) (i+2) B

def towerLeaf {j : Nat} (lo : j < 9)
    (r : Proof Δ (Inputs.row (Nested.test k) (Nested.config N tab p board s log bound w (Env.obj w))
      (tagTerm j f) x z)) :
    Proof Δ (Nested.tree k N tab p board s log bound w (tagTerm j f) x
      (node (header (tagTerm j f) x w z) .zero .zero)) :=
  Parametric.make (.conjIntro r (.conjIntro (inactive (by omega))
    (.conjIntro (inactive (by omega)) (inactive (by omega)))))

def towerEmit {w z : Term n} {σ : Nat → Num} {i : Nat} (dir : Directory n) (A : Signed.Formula)
    (rows : Proof Δ (files k N tab p board s log bound dir w σ z i A)) :
    let r := emit dir w σ z i A
    Proof Δ (Nested.tree k N tab p board s log bound w (quoted σ A) r.value r.tree) := by
  match A with
  | .atom (.eq a b) =>
    have e : Proof Δ (.eq (quoted σ (.atom (.eq a b)))
        (joinCode 6 (val (num (subTerm σ a))) (val (num (subTerm σ b))))) :=
      Encode.tag 6 (Encode.join (ident _) (ident _))
    exact Parametric.relabel (.refl _) e.symmEq (.refl _)
      (towerLeaf (j := 6) (by decide) (Nested.positive (by decide)))
  | .atom (.lt a b) =>
    have e : Proof Δ (.eq (quoted σ (.atom (.lt a b)))
        (joinCode 7 (val (num (subTerm σ a))) (val (num (subTerm σ b))))) :=
      Encode.tag 7 (Encode.join (ident _) (ident _))
    exact Parametric.relabel (.refl _) e.symmEq (.refl _)
      (towerLeaf (j := 7) (by decide) (Nested.positive (by decide)))
  | .neg B =>
    have e : Proof Δ (.eq (quoted σ (.neg B)) (tagTerm 8 (quoted σ B))) := Encode.tag 8 (ident _)
    exact Parametric.relabel (.refl _) e.symmEq (.refl _)
      (towerLeaf (j := 8) (x := (dir (i+3)).1) (z := (dir (i+3)).2) (by decide) rows)
  | .conj B C =>
    have e : Proof Δ (.eq (quoted σ (.conj B C)) (joinCode 9 (quoted σ B) (quoted σ C))) :=
      Encode.tag 9 (Encode.join (ident _) (ident _))
    have l := towerEmit (z := fst z) (i := i+2) (σ := σ) (w := w) dir B (.conjLeft rows)
    have r := towerEmit (z := snd z) (i := i+2+(Answers.table B).length) (σ := σ) (w := w) dir C (.conjRight rows)
    exact Parametric.relabel (.refl _) e.symmEq (.refl _) (Nested.combine .zero l r)
  | .ex B =>
    have e : Proof Δ (.eq (quoted σ (.ex B)) (tagTerm 11 (quoted (Aux.under σ) B))) :=
      Encode.tag 11 (ident _)
    have body := towerEmit (z := snd z) (i := i+2) (σ := Aux.under σ)
      (w := Env.extended true w (fst z)) dir B rows
    exact Parametric.relabel (.refl _) e.symmEq (.refl _) (Nested.packNumber .zero .zero body)
termination_by structural A

end TimeTravelZF.Inaccessible.Induction.NumericBridge
