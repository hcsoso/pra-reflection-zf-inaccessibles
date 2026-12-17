import TimeTravelZF.CounterTransport
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

namespace Script.Counter
open Script.Scan TreeScan
variable {n : Nat} {Δ : List (Formula n)} {p a l t x y s d : Term n}

namespace Template
open Rename
variable {m : Nat} {ρ u v : Rename.Slots n} {g b q r k : Term n}


/-- A pattern abbreviates a pure formula. In value i x the number i
selects a PRA input and x selects a bound set variable. -/
inductive Pattern where
  | eq (x y : Nat)
  | mem (x y : Nat)
  | value (i x : Nat)
  | neg (A : Pattern)
  | conj (A B : Pattern)
  | ex (A : Pattern)
  deriving DecidableEq

namespace Pattern

def ofZF : ZF.Formula → Pattern
  | .eq x y => .eq x y
  | .mem x y => .mem x y
  | .neg A => .neg (ofZF A)
  | .conj A B => .conj (ofZF A) (ofZF B)
  | .ex A => .ex (ofZF A)

def code (ρ v : Rename.Slots n) : Pattern → Term n
  | .eq x y => joinCode 0 (v x) (v y)
  | .mem x y => joinCode 1 (v x) (v y)
  | .value i x => Numerals.result (ρ i) (v x)
  | .neg A => negCode (code ρ v A)
  | .conj A B => sourceJoin (code ρ v A) (code ρ v B)
  | .ex A => existsCode (code ρ (extend v) A)

theorem quoted (A : ZF.Formula) : code ρ v (ofZF A) = shapeTerm 0 v A := by
  induction A generalizing v with
  | eq | mem => rfl
  | neg A ih | ex A ih => simp only [ofZF, code, shapeTerm, ih]; rfl
  | conj A B ih jh => simp only [ofZF,code,shapeTerm,ih,jh]; rfl

def rename (σ : Nat → Nat) : Pattern → Pattern
  | .eq x y => .eq (σ x) (σ y)
  | .mem x y => .mem (σ x) (σ y)
  | .value i x => .value i (σ x)
  | .neg A => .neg (rename σ A)
  | .conj A B => .conj (rename σ A) (rename σ B)
  | .ex A => .ex (rename (ZF.up σ) A)

def lift := rename Nat.succ
def plug (x : Nat) := rename (ZF.push x id)

theorem renamed (A : Pattern) (σ : Nat → Nat) :
    code ρ v (rename σ A) = code ρ (v ∘ σ) A := by
  induction A generalizing v σ with
  | eq | mem | value => rfl
  | neg A ih => rw [rename,code,code,ih]
  | conj A B ih jh => rw [rename,code,code,ih,jh]
  | ex A ih =>
    have e : extend v ∘ ZF.up σ = extend (v ∘ σ) := by
      funext i
      cases i <;> rfl
    rw [rename,code,code,ih,e]

def width : Pattern → Nat
  | .eq x y | .mem x y => max (x+1) (y+1)
  | .value _ x => x+1
  | .neg A => width A
  | .conj A B => max (width A) (width B)
  | .ex A => width A - 1

theorem ofZF_width (A : ZF.Formula) : (ofZF A).width = A.freeBound := by
  induction A <;> simp only [ofZF,width,ZF.Formula.freeBound, *]

def scope {m : Nat} {d : Term n} {v : Rename.Slots n} (ρ : Rename.Slots n) (A : Pattern) (fit : A.width ≤ m)
    (h : Clauses.Covers Δ d m v) : Proof Δ (fitsAt d (code ρ v A)) := by
  match A with
  | .eq i j =>
    simp only [width] at fit
    exact Clauses.atomScope 0 (by decide) (h i (by omega)) (h j (by omega))
  | .mem i j =>
    simp only [width] at fit
    exact Clauses.atomScope 1 (by decide) (h i (by omega)) (h j (by omega))
  | .value i x => exact Numerals.resultFits _ (h x fit)
  | .neg A => exact negateFit (scope ρ A fit h)
  | .conj A B =>
    have p := Nat.max_le.mp fit
    exact formJoin (scope ρ A p.1 h) (scope ρ B p.2 h)
  | .ex A =>
    simp only [width] at fit
    exact formExists (scope ρ A (by omega) h.more)
termination_by structural A

def action {m : Nat} {r : Term n} {u v : Rename.Slots n} {f : Program 2} (A : Pattern) (fit : A.width ≤ m)
    (room : Room Δ (code ρ u A) r k) (e : Matches Δ f r k m u v) :
    Proof Δ (.eq (Rename.entry f (code ρ u A) r k) (code ρ v A)) := by
  match A with
  | .eq i j =>
    simp only [width] at fit
    exact (atAtom f 0 (by decide) _ _ _ _).eqTrans
      (mapTwo .nodeCode (.refl _) (mapTwo .pairCode (e i (by omega)) (e j (by omega))))
  | .mem i j =>
    simp only [width] at fit
    exact (atAtom f 1 (by decide) _ _ _ _).eqTrans
      (mapTwo .nodeCode (.refl _) (mapTwo .pairCode (e i (by omega)) (e j (by omega))))
  | .value i x =>
    exact (Numerals.mapResult f room).eqTrans (Numerals.resultCongr _ (e x fit))
  | .neg A =>
    exact (atNeg _ _ _ _ room.fits).eqTrans (mapTwo .nodeCode (.refl _)
      (action A fit (room.below (bodySmaller _ _)) e))
  | .conj A B =>
    have p := Nat.max_le.mp fit
    exact (atJoin _ _ _ _ _ room.fits).eqTrans
      (Numerals.joinEq (action A p.1 (room.below (leftSmaller _ _ _)) e)
        (action B p.2 (room.below (rightSmaller _ _ _)) e))
  | .ex A =>
    simp only [width] at fit
    have lt := bodySmaller (Δ := Δ) (.numeral 4) (code ρ (extend u) A)
    exact (atExists _ _ _ _ room.fits).eqTrans (mapTwo .nodeCode (.refl _)
      (action A (by omega) (room.bind lt) (e.more (room.deeper lt))))
termination_by structural A

def liftedCode (ρ v : Rename.Slots n) (A : Pattern) :
    Proof Δ (.eq (.unary formulaLift (code ρ v A)) (code ρ (extend v) (lift A))) := by
  rw [lift,renamed]
  exact (Numerals.liftStart _).eqTrans (action A (Nat.le_refl _) (initial _ _)
    (fun i _ => Numerals.liftAt _ (v i)))

def pluggedCode (ρ v : Rename.Slots n) (A : Pattern) (x : Nat) :
    Proof Δ (.eq (.binary formulaInstantiate (code ρ (extend v) A) (v x)) (code ρ v (plug x A))) := by
  have e : v ∘ ZF.push x id = ZF.push (v x) v := by
    funext i
    cases i <;> rfl
  rw [plug,renamed,e]
  exact (Rename.launch _ _ _).eqTrans (action A (Nat.le_succ _) (initial _ _)
    (Clauses.slots _ _ _ _))

end Pattern

end Template

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
