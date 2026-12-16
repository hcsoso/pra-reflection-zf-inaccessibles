import TimeTravelZF.SeparateTree

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Separate
open Script.Scan ZF.Bisimulation Lowering Witness
open Source.Family (arg lawP atom comparisonP)
open Source.Schema (selectP selectMatrix liftRaw extract single)
open Source.Skeleton (selectRaw)
open Source.Clause (extend renderP)
local notation "C" => Source.Matrix.cons

variable {a b x y d k : Term n} {xs : Fin 2 → Term n}
variable {p u v g h f l : Program 2} {q : Program 3}

open Source.Skeleton (formP context emit)
def run (extra : Program 3) (sc : Proof Δ (fitsAt d a))
    (e : Proof Δ (.eq (.app (.proj 0) xs) a)) (i : Nat) (Γ : Ctx) (t : Tree)
    (ok : t.check (1+i) 0 Γ = true) (valid : ready i Γ t = true) :
    Proof Δ (Checked (scanWith extra) xs (emit seed i t Γ) (context seed i Γ)) := by
  have path := Witness.paths (extras extra)
  have leaf := Leaf.active (Witness.append 32 extra)
  match t with
  | .clash A =>
    simp only [Tree.check, Bool.and_eq_true, containsAt_iff] at ok
    exact Witness.close path.toPaths (find xs i A Γ ok.1) (find xs i A.neg Γ ok.2)
  | .keep Λ t =>
    simp only [Tree.check, Bool.and_eq_true, selectable_iff] at ok
    simp only [ready, Bool.and_eq_true, decide_eq_true_eq] at valid
    exact explicitKeep (retained extra valid.1.1 valid.1.2) (subset xs i Γ Λ ok.1)
      (run extra sc e i Λ t ok.2 valid.2)
  | .cut A t u =>
    simp only [Tree.check, Bool.and_eq_true] at ok
    simp only [ready, Bool.and_eq_true] at valid
    exact Witness.cut path.toPaths (u := formP seed i A)
      (run extra sc e i (A :: Γ) t ok.1.2 valid.1)
      (run extra sc e i (A.neg :: Γ) u ok.2 valid.2)
  | .unpack A B t =>
    simp only [Tree.check, Bool.and_eq_true, containsAt_iff] at ok
    exact Witness.unpack path.toPaths (u := formP seed i A) (v := formP seed i B)
      (find xs i (A.conj B) Γ ok.1) (run extra sc e i (A :: B :: Γ) t ok.2 valid)
  | .split A B t u =>
    simp only [Tree.check, Bool.and_eq_true, containsAt_iff] at ok
    simp only [ready, Bool.and_eq_true] at valid
    exact Witness.split path.toPaths (u := formP seed i A) (v := formP seed i B)
      (find xs i (A.conj B).neg Γ ok.1.1)
      (run extra sc e i (A.neg :: Γ) t ok.1.2 valid.1)
      (run extra sc e i (B.neg :: Γ) u ok.2 valid.2)
  | .doubleNeg A t =>
    simp only [Tree.check, Bool.and_eq_true, containsAt_iff] at ok
    exact double path.toPaths (u := formP seed i A) (find xs i A.neg.neg Γ ok.1)
      (run extra sc e i (A :: Γ) t ok.2 valid)
  | .witness A t =>
    simp only [Tree.check, Bool.and_eq_true, containsAt_iff] at ok
    simp only [ready, Bool.and_eq_true] at valid
    exact Witness.witness path (u := formP seed (i+1) A) (find xs i A.ex Γ ok.1)
      (liftList sc e i Γ valid.1)
      (run extra sc e (i+1) (A :: Γ.map F.lift) t ok.2 valid.2)
  | .instanceAt A j t =>
    simp only [Tree.check, Bool.and_eq_true, containsAt_iff] at ok
    simp only [ready, Bool.and_eq_true] at valid
    exact Witness.instantiate path (u := formP seed (i+1) A) (j := j)
      (find xs i A.ex.neg Γ ok.1.2) (instanceEq sc e i j A valid.1)
      (run extra sc e i ((A.inst j).neg :: Γ) t ok.2 valid.2)
  | .trans j b c =>
    simp only [Tree.check, Bool.and_eq_true, containsAt_iff] at ok
    exact Leaf.trans leaf j b c (find xs i (.prec j b) Γ ok.1.1)
      (find xs i (.prec b c) Γ ok.1.2) (find xs i (F.prec j c).neg Γ ok.2)
  | .edge j b =>
    simp only [Tree.check, Bool.and_eq_true, containsAt_iff] at ok
    exact Leaf.edge leaf j b (find xs i (.mem j b) Γ ok.1) (find xs i (F.prec j b).neg Γ ok.2)
  | .commonRoof j b =>
    simp only [Tree.check, containsAt_iff] at ok
    exact Leaf.commonRoof leaf j b (find xs i (common j b).neg Γ ok)
  | .insertFailures j b B =>
    simp only [ready, decide_eq_true_eq] at valid
    obtain ⟨rfl,rfl,rfl,rfl⟩ := valid
    simp only [Tree.check, Bool.and_eq_true, containsAt_iff] at ok
    exact Leaf.insert leaf sc e (find xs 1 (.roof 0) Γ ok.1.1.2)
      (find xs 1 (.prec 1 0) Γ ok.1.2) (find xs 1 (insertAt 1 0 testCode).neg Γ ok.2)
  | .witnessN .. | .instanceN .. | .cover .. | .eqMember .. | .refl .. | .eqContainer ..
  | .eqCoord .. | .collection .. | .regular .. | .bankExists | .bankMember .. | .bankSupply ..
  | .rowDown .. | .rowUp .. | .least .. | .calculate .. | .nonzero .. | .rowEq ..
  | .predCases .. | .makeGap .. | .readGap .. => contradiction
termination_by structural t

end TreeScan.Separate

end TimeTravelZF.Aux.Replay.Numeric.Internal
