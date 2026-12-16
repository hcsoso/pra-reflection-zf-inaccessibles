import TimeTravelZF.SeparateSlots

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

open Source.Skeleton (formP context)
variable {s : Program 2} {c j l m : Nat} {σ : Nat → Nat}

def fragment : F → Bool
  | .eq .. | .mem .. | .prec .. | .roof .. => true
  | .neg A | .ex A => fragment A
  | .conj A B => fragment A && fragment B
  | _ => false

def precEq (xs : Fin 2 → Term n) (i j : Nat) :
    Proof Δ (.eq (.app (Source.Quote.form (.prec i j)) xs) (joinCode 2 (.numeral i) (.numeral j))) :=
  fixedEq 2 (binaryComp .pairCode _ _ xs (numeralEquation xs i) (numeralEquation xs j))

def prec (h : Change s c j l m σ) (xs : Fin 2 → Term n) (i t : Nat) :
    On Δ xs s c j (Source.Quote.form (.prec i t)) (Source.Quote.form (.prec (σ i) (σ t))) := by
  refine Witness.change (precEq xs i t) (precEq xs _ _) ?_
  intro r k _ lev dat
  exact (Rename.Target.atPrec s _ _ r k).eqTrans
    (mapTwo .nodeCode (.refl _) (mapTwo .pairCode
      (slotAt (h.index i) lev dat) (slotAt (h.index t) lev dat)))

def roof (h : Change s c j l m σ) (xs : Fin 2 → Term n) (i : Nat) :
    On Δ xs s c j (Source.Quote.form (.roof i)) (Source.Quote.form (.roof (σ i))) := by
  refine Witness.change (fixedEq 3 (numeralEquation xs i)) (fixedEq 3 (numeralEquation xs (σ i))) ?_
  intro r k _ lev dat
  exact (Rename.Target.atRoof s _ r k).eqTrans
    (mapTwo .nodeCode (.refl _) (slotAt (h.index i) lev dat))

def rename (sc : Proof Δ (fitsAt d a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a))
    {s : Program 2} {c j l m : Nat} {σ : Nat → Nat}
    (h : Change s c j l m σ) (A : F) (ok : fragment A = true) :
    On Δ xs s c j (formP seed l A) (formP seed m (A.rename σ)) := by
  intro r k room lev dat
  match A with
  | .eq i _ => exact moveHole h i sc e room lev dat
  | .mem i t => exact raw xs (h.index i) (h.index t) room lev dat
  | .prec i t => exact prec h xs i t room lev dat
  | .roof i => exact roof h xs i room lev dat
  | .neg A => exact Witness.negP (rename sc e h A ok) room lev dat
  | .conj A B =>
    have parts := Bool.and_eq_true_iff.mp ok
    exact Witness.bothP (rename sc e h A parts.1) (rename sc e h B parts.2) room lev dat
  | .ex A => exact Witness.exP (rename sc e h.below A ok) room lev dat
  | .bank _ | .row .. | .numEq .. | .lt .. | .exN _ => contradiction
termination_by structural A

def liftList (sc : Proof Δ (fitsAt d a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a))
    (l : Nat) (Γ : Ctx) (ok : Γ.all fragment = true) :
    Shift Δ xs (context seed l Γ) (context seed (l+1) (Γ.map F.lift)) := by
  match Γ with
  | [] => exact Witness.empty xs
  | A :: Γ =>
    have parts := Bool.and_eq_true_iff.mp ok
    exact Witness.cons (rename sc e (lifting l) A parts.1) (liftList sc e l Γ parts.2)
termination_by structural Γ

def instanceEq (sc : Proof Δ (fitsAt d a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a))
    (l j : Nat) (A : F) (ok : fragment A = true) :
    Proof Δ (.eq (Inst.result (.app (formP seed (l+1) A) xs) (.numeral j))
      (.app (formP seed l (A.inst j)) xs)) :=
  renamed (rename sc e (opening l j) A ok)

end TreeScan.Separate

end TimeTravelZF.Aux.Replay.Numeric.Internal
