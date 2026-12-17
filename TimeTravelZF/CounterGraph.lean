import TimeTravelZF.CounterChoose

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

namespace Script.Counter
open Script.Scan TreeScan
variable {n : Nat} {Δ : List (Formula n)} {p a l t x y s d : Term n}

namespace Evaluation
open TreeScan.Travel.Inputs
open TreeScan.Travel.Agreement.ProofTree.Depth.Ledger.Seal.Back.Uniform
variable {g b q w : Term n} {xs : List (Term n)} {P Q : Formula n}

open Template
variable {ρ : Rename.Slots n} {Γ Ω : List Pattern} {A : Pattern}

namespace Graph
open Extension
variable {B : Pattern} {m i j : Nat}

theorem renameTwice (A : Pattern) (σ τ : Nat → Nat) :
    (A.rename σ).rename τ = A.rename (τ ∘ σ) := by
  induction A generalizing σ τ with
  | ex a ih =>
    have e : ZF.up τ ∘ ZF.up σ = ZF.up (τ ∘ σ) := by
      funext i; cases i <;> rfl
    rw [Pattern.rename,Pattern.rename,Pattern.rename,ih,e]
  | _ => simp only [Pattern.rename,Function.comp_apply, *]

theorem renameSelf (A : Pattern) : A.rename id = A := by
  induction A with
  | ex a ih =>
    have e : ZF.up id = id := by funext i; cases i <;> rfl
    rw [Pattern.rename,e,ih]
  | _ => simp only [Pattern.rename,id_eq, *]

/-- Slot zero is the output. The remaining slots are parameters. -/
def shift (k x : Nat) := ZF.push x (fun i => i+k)
def atSlot (A : Pattern) (k x : Nat) := A.rename (shift k x)
def failure (A B : Pattern) := (A.conj B.neg).ex
def step (A : Pattern) := ((atSlot A 2 0).conj (successor 0 1)).ex

theorem unshift (A : Pattern) (x : Nat) :
    ((A.rename (ZF.up Nat.succ)).rename (ZF.up Nat.succ)).plug x = atSlot A 2 x := by
  unfold Pattern.plug atSlot
  rw [renameTwice,renameTwice]
  congr 1
  funext j
  cases j <;> rfl

theorem plugStep (A : Pattern) :
    ((atSlot A 2 0).rename (ZF.up Nat.succ)).plug 0 = atSlot A 2 0 := by
  unfold Pattern.plug atSlot
  rw [renameTwice,renameTwice]
  congr 1
  funext j
  cases j <;> rfl

def monotone (A B : Pattern) :
    Derives m [(failure A B).neg,failure (step A) (step B)] := by
  refine .witness _ (.tail _ (.head _)) ?_
  refine .unpack (step A) (step B).neg (.head _) ?_
  refine .witness _ (.head _) ?_
  refine .unpack (atSlot A 2 0) (successor 0 1) (.head _) ?_
  refine .instanceAt (((atSlot B 2 0).rename (ZF.up Nat.succ)).conj (successor 0 2))
    0 (by omega) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) ?_
  rw [show (((atSlot B 2 0).rename (ZF.up Nat.succ)).conj (successor 0 2)).plug 0 =
      (atSlot B 2 0).conj (successor 0 1) from congrArg
        (fun p : Pattern => p.conj (successor 0 1)) (plugStep B)]
  refine .split (atSlot B 2 0) (successor 0 1) (.head _) ?_ ?_
  · refine .instanceAt (((A.rename (ZF.up Nat.succ)).rename (ZF.up Nat.succ)).conj
      ((B.rename (ZF.up Nat.succ)).rename (ZF.up Nat.succ)).neg) 0 (by omega) ?_ ?_
    · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    · rw [show (((A.rename (ZF.up Nat.succ)).rename (ZF.up Nat.succ)).conj
          ((B.rename (ZF.up Nat.succ)).rename (ZF.up Nat.succ)).neg).plug 0 =
          (atSlot A 2 0).conj (atSlot B 2 0).neg from
        (congrArg (fun a : Pattern => a.conj (((B.rename (ZF.up Nat.succ)).rename (ZF.up Nat.succ)).plug 0).neg) (unshift A 0)).trans
          (congrArg (fun b : Pattern => (atSlot A 2 0).conj b.neg) (unshift B 0))]
      refine .split (atSlot A 2 0) (atSlot B 2 0).neg (.head _) ?_ ?_
      · exact .clash (atSlot A 2 0) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
      · exact .clash (atSlot B 2 0).neg (.tail _ (.tail _ (.head _))) (.head _)
  · exact .clash (successor 0 1) (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)

end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
