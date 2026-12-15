import TimeTravelZF.SetAxioms
import TimeTravelZF.SignedProof

/-! Two independent de Bruijn contexts. A number term has no object
variables, and object terms are just indices. The embedding from pure
formulas is the only input to the object construction schemes. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux
open ZF
abbrev Num := Signed.Term

def width : Num → Nat
  | .var i => i+1
  | .zero => 0
  | .succ a => width a
  | .add a b | .mul a b => max (width a) (width b)

def subTerm (σ : Nat → Num) : Num → Num
  | .var i => σ i
  | .zero => .zero
  | .succ a => .succ (subTerm σ a)
  | .add a b => .add (subTerm σ a) (subTerm σ b)
  | .mul a b => .mul (subTerm σ a) (subTerm σ b)

def nextVar (i : Nat) : Num := .var (i+1)
def under (σ : Nat → Num) : Nat → Num :=
  push (.var 0) (subTerm nextVar ∘ σ)

inductive F where
  | eq (i j : Nat)
  | mem (i j : Nat)
  | prec (i j : Nat)
  | roof (i : Nat)
  | bank (i : Nat)
  | row (a : Num) (i : Nat)
  | numEq (a b : Num)
  | lt (a b : Num)
  | neg (A : F)
  | conj (A B : F)
  | ex (A : F)
  | exN (A : F)
  deriving DecidableEq

namespace F

def imp (A B : F) := neg (conj A B.neg)
def iff (A B : F) := conj (imp A B) (imp B A)
def all (A : F) := neg (ex A.neg)

def obj : F → Nat
  | .eq i j | .mem i j | .prec i j => max (i+1) (j+1)
  | .roof i | .bank i | .row _ i => i+1
  | .numEq .. | .lt .. => 0
  | .neg A | .exN A => obj A
  | .conj A B => max (obj A) (obj B)
  | .ex A => obj A - 1

def num : F → Nat
  | .eq .. | .mem .. | .prec .. | .roof .. | .bank .. => 0
  | .row a _ => width a
  | .numEq a b | .lt a b => max (width a) (width b)
  | .neg A | .ex A => num A
  | .conj A B => max (num A) (num B)
  | .exN A => num A - 1

def Fits (n m : Nat) (A : F) := A.obj ≤ n ∧ A.num ≤ m

def rename (σ : Nat → Nat) : F → F
  | .eq i j => .eq (σ i) (σ j)
  | .mem i j => .mem (σ i) (σ j)
  | .prec i j => .prec (σ i) (σ j)
  | .roof i => .roof (σ i)
  | .bank i => .bank (σ i)
  | .row a i => .row a (σ i)
  | .numEq a b => .numEq a b
  | .lt a b => .lt a b
  | .neg A => .neg (rename σ A)
  | .conj A B => .conj (rename σ A) (rename σ B)
  | .ex A => .ex (rename (up σ) A)
  | .exN A => .exN (rename σ A)

def substN (σ : Nat → Num) : F → F
  | .eq i j => .eq i j
  | .mem i j => .mem i j
  | .prec i j => .prec i j
  | .roof i => .roof i
  | .bank i => .bank i
  | .row a i => .row (subTerm σ a) i
  | .numEq a b => .numEq (subTerm σ a) (subTerm σ b)
  | .lt a b => .lt (subTerm σ a) (subTerm σ b)
  | .neg A => .neg (substN σ A)
  | .conj A B => .conj (substN σ A) (substN σ B)
  | .ex A => .ex (substN σ A)
  | .exN A => .exN (substN (under σ) A)

def lift (A : F) := A.rename Nat.succ
def inst (A : F) (i : Nat) := A.rename (push i id)
def liftN (A : F) := A.substN nextVar
def instN (A : F) (a : Num) := A.substN (push a Signed.Term.var)

def embed : Formula → F
  | .eq i j => .eq i j
  | .mem i j => .mem i j
  | .neg a => .neg (embed a)
  | .conj a b => .conj (embed a) (embed b)
  | .ex a => .ex (embed a)

theorem embed_rename (A : Formula) (σ : Nat → Nat) :
    (embed A).rename σ = embed (A.rename σ) := by
  induction A generalizing σ <;> simp only [embed, rename, Formula.rename, *]

theorem embed_fits {n : Nat} {A : Formula} (h : A.Scoped n) (m : Nat) :
    (embed A).Fits n m := by
  have e : (embed A).obj = A.freeBound ∧ (embed A).num = 0 := by
    clear h
    induction A <;> simp_all [embed, obj, num, Formula.freeBound]
  exact ⟨by rw [e.1]; exact h, by rw [e.2]; omega⟩

theorem commute (A : F) (σ : Nat → Nat) (τ : Nat → Num) :
    (A.rename σ).substN τ = (A.substN τ).rename σ := by
  induction A generalizing σ τ <;> simp only [rename, substN, *]

theorem rename_comp (A : F) (τ σ : Nat → Nat) :
    (A.rename σ).rename τ = A.rename (τ ∘ σ) := by
  induction A generalizing τ σ <;> simp only [rename, Function.comp_apply, up_comp, *]

end F
end TimeTravelZF.Aux
