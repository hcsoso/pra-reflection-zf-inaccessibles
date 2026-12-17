import TimeTravelZF.CounterSuccessorMeaning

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

namespace Atom
variable {U V : Pattern}


def body (A B R : Pattern) :=
  (atSlot A 2 1).conj ((atSlot B 2 0).conj R)

def pair (A B R : Pattern) := (body A B R).ex.ex

def twice (A : Pattern) := A.lift.lift

theorem both (A : Pattern) :
    ((((A.rename (ZF.up (ZF.up Nat.succ))).rename (ZF.up (ZF.up Nat.succ))).ex.plug 1)
      = ((A.rename (ZF.up (ZF.push 1 (Nat.succ ∘ Nat.succ)))).ex)) := by
  simp only [Pattern.plug,Pattern.rename,renameTwice]
  congr 2
  funext i
  cases i with
  | zero => rfl
  | succ i => cases i <;> rfl

theorem cancel (A : Pattern) :
    ((A.rename (ZF.up (ZF.push 1 (Nat.succ ∘ Nat.succ)))).plug 0) = A := by
  unfold Pattern.plug
  rw [renameTwice]
  have e : ZF.push 0 id ∘ ZF.up (ZF.push 1 (Nat.succ ∘ Nat.succ)) = id := by
    funext i
    cases i with
    | zero => rfl
    | succ i => cases i <;> rfl
  rw [e,renameSelf]

def instantiate (C : Pattern) (h : (twice C.ex.ex).neg ∈ Γ)
    (s : Derives (m+2) (C.neg :: Γ)) : Derives (m+2) Γ := by
  refine .instanceAt (((C.rename (ZF.up (ZF.up Nat.succ))).rename (ZF.up (ZF.up Nat.succ))).ex)
    1 (by omega) h ?_
  rw [both]
  refine .instanceAt _ 0 (by omega) (.head _) ?_
  rw [cancel]
  exact weaken s (keep (fun _ e => .tail _ e) _)

def applyFailure (A B : Pattern) (u : Nat) (hu : u < m)
    (h : (twice (failure A B)).neg ∈ Γ)
    (yes : atSlot A 2 u ∈ Γ) (no : (atSlot B 2 u).neg ∈ Γ) : Derives m Γ := by
  refine .instanceAt (((A.rename (ZF.up Nat.succ)).rename (ZF.up Nat.succ)).conj
    ((B.rename (ZF.up Nat.succ)).rename (ZF.up Nat.succ)).neg) u hu h ?_
  have e := congrArg (fun a : Pattern => a.conj
    (((B.rename (ZF.up Nat.succ)).rename (ZF.up Nat.succ)).plug u).neg) (unshift A u)
  have f := e.trans (congrArg (fun b : Pattern => (atSlot A 2 u).conj b.neg) (unshift B u))
  refine .split (atSlot A 2 u) (atSlot B 2 u).neg ?_ ?_ ?_
  · exact (congrArg Pattern.neg f) ▸ List.Mem.head _
  · exact .clash _ (.tail _ (.tail _ yes)) (.head _)
  · exact .clash _ (.tail _ (.tail _ no)) (.head _)

def mono (A B U V R : Pattern) :
    Derives m [(failure A U).neg,(failure B V).neg,pair A B R,(pair U V R).neg] := by
  refine .witness (body A B R).ex (.tail _ (.tail _ (.head _))) (.witness _ (.head _) ?_)
  refine .unpack (atSlot A 2 1) ((atSlot B 2 0).conj R) (.head _) ?_
  refine .unpack (atSlot B 2 0) R (.tail _ (.head _)) ?_
  refine instantiate (body U V R) ?_ ?_
  · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
  refine .split (atSlot U 2 1) ((atSlot V 2 0).conj R) (.head _) ?_ ?_
  · exact applyFailure A U 1 (by omega) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
      (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
  · refine .split (atSlot V 2 0) R (.head _) ?_ ?_
    · exact applyFailure B V 0 (by omega) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
        (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    · exact .clash R (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)

end Atom
end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
