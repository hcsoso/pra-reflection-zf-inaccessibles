import TimeTravelZF.BoundaryTITowerEmit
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

def deepNumber {op : Program 2} {B : Aux.F} (t : Term n)
    (body : Proof Δ (Parametric.valid op N p s log (Env.extended true w t) (val (form B)) x c))
    (h : Proof Δ (Deep.ok c)) :
    Proof Δ (Deep.ok (node (header (tagTerm 11 (val (form B))) (tagTerm 4 (Travel.pair t x)) w .zero)
      c .zero)) := by
  have root := Proof.conjLeft (Proof.conjLeft (Nested.Right.ArithmeticCopy.read body h))
  exact Deep.make _ _ (.conjIntro
    (Truth.ofNumber (Encode.tag 11 (Encode.ident (form B))) (Truth.introduce (leftField 4 t x) root))
    (.conjIntro (inactive (by decide))
      (.conjIntro (inactive (by decide)) (.impIntro (PRA.under _ h)))))

def deepEmit {xs : List (Term n)} {w z : Term n} {σ : Nat → Num} {i : Nat}
    (dir : Directory n) (A : Signed.Formula) (h : Matches Δ w σ xs A.arity)
    (ok : Proof Δ (Witness.supports xs z A))
    (rows : Proof Δ (files k N tab p board s log bound dir w σ z i A)) :
    Proof Δ (Deep.ok (emit dir w σ z i A).tree) := by
  match A with
  | .atom (.eq a b) =>
    exact (Built.atomic (N := N) (s := s) (log := log) (p := p) (D := .eq a b) h ok).deep
  | .atom (.lt a b) =>
    exact (Built.atomic (N := N) (s := s) (log := log) (p := p) (D := .lt a b) h ok).deep
  | .neg B =>
    exact Deep.leaf (q := 8) (by decide) (Truth.denial _ _ _)
  | .conj B C =>
    have l := deepEmit (z := fst z) (i := i+2) dir B (h.restrict (Nat.le_max_left _ _))
      (.conjLeft ok) (.conjLeft rows)
    have r := deepEmit (z := snd z) (i := i+2+(Answers.table B).length) dir C
      (h.restrict (Nat.le_max_right _ _)) (.conjRight ok) (.conjRight rows)
    exact Deep.combine l r
  | .ex B =>
    have body := towerEmit (z := snd z) (i := i+2) (σ := Aux.under σ)
      (w := Env.extended true w (fst z)) dir B rows
    have d := deepEmit (z := snd z) (i := i+2) dir B
      ((h.extend (fst z)).restrict (by simp only [Signed.Formula.arity]; omega)) ok rows
    exact deepNumber (B := ArithTransfer.numeric (Aux.under σ) B) (fst z) body d
termination_by structural A

def certified (k : Nat) (N tab p board s log bound labels w f : Term n) (r : Output n) :=
  Formula.conj (Nested.tree k N tab p board s log bound w f r.value r.tree)
    (.conj (guarded labels s r.tree) (Deep.ok r.tree))

def towerProof (dir : Directory n) (labels : Term n) (h : Matches Δ w σ xs A.arity)
    (ok : Proof Δ (Witness.supports xs z A))
    (rows : Proof Δ (files k N tab p board s log bound dir w σ z i A)) :
    Proof Δ (certified k N tab p board s log bound labels w (quoted σ A) (emit dir w σ z i A)) :=
  .conjIntro (towerEmit dir A rows) (.conjIntro (guards dir labels s w σ z i A) (deepEmit dir A h ok rows))

end TimeTravelZF.Inaccessible.Induction.NumericBridge
