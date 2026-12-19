import TimeTravelZF.BoundaryTIProvenanceLog
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Library TreeScan.Travel TreeScan.Travel.Agreement
open ProofTree.Depth Inputs Inputs.Archive Inputs.Archive.Links
open Inputs.Archive.Links.Cert.Vault.Correspondence (agreement)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open NumericBridge (Matches quoted)
open NumericBridge renaming Position → Occurs
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (frameOf)
variable {n m : Nat} {Δ : List (Formula n)} {w z x y t g : Term n}
variable {xs : List (Term n)} {i j d : Nat} {A T : Signed.Formula}
def slots (w : Term n) (xs : List (Term n)) : Nat → Formula n
  | 0 => .eq .zero .zero
  | j+1 => .conj (.eq (Eval.frame w j) (xs.getD j .zero)) (slots w xs j)

def encode {d : Nat} (h : Matches Δ w Signed.Term.var xs d) : Proof Δ (slots w xs d) := by
  match d with
  | 0 => exact .refl _
  | j+1 => exact .conjIntro (h j (Nat.lt_succ_self _)) (encode (d := j) (h.restrict (Nat.le_succ _)))
termination_by structural d

def decode {d : Nat} (h : Proof Δ (slots w xs d)) : Matches Δ w Signed.Term.var xs d := by
  intro i hi
  match d with
  | 0 => omega
  | j+1 =>
    by_cases e : i = j
    · subst i; exact .conjLeft h
    exact decode (d := j) (.conjRight h) i (by omega)
termination_by structural d

theorem substMatches (σ : Fin n → Term m) (w : Term n) (xs : List (Term n)) (d : Nat) :
    (slots w xs d).subst σ = slots (w.subst σ) (xs.map (Term.subst σ)) d := by
  induction d with
  | zero => simp only [slots,Formula.subst,Term.subst_zero]
  | succ d ih =>
    simp only [slots,Formula.subst,Eval.frame,Eval.slots,Env.get,Env.nums,
      Term.subst_binary,Term.subst_unary,numberSubst,ih,List.getD,List.getElem?_map]
    cases xs[d]? <;> simp [Term.subst_zero]

def packed (h : Matches Δ w Signed.Term.var xs d) (scope : d ≤ xs.length) :
    Matches Δ w Signed.Term.var (Answers.vector d (Answers.pack xs)) d :=
  fun j hj => (h j hj).eqTrans (NumericBridge.projection xs (Nat.lt_of_lt_of_le hj scope) hj)

end TimeTravelZF.Inaccessible.Induction.Provenance
