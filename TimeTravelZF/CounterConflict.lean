import TimeTravelZF.CounterUnique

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

open Template Extension
namespace Conflict

def pair (f : Nat → Pattern) := ((f 1).conj ((f 0).conj (Pattern.eq 1 0).neg)).ex.ex
def prev := pair (Pattern.value 0)
def step (x : Nat) := ((Pattern.value 0 0).conj (successor 0 (x+1))).ex
def next := pair step

def openPair (f : Nat → Pattern) {m : Nat} {Γ : List Pattern}
    (sub : Derives (m+2) (f 1 :: f 0 :: (Pattern.eq 1 0).neg :: (Γ.map Pattern.lift).map Pattern.lift)) :
    Derives m (pair f :: Γ) := by
  refine .witness _ (.head _) (.witness _ (.head _) ?_)
  refine .unpack (f 1) ((f 0).conj (Pattern.eq 1 0).neg) (.head _) ?_
  refine .unpack (f 0) (Pattern.eq 1 0).neg (.tail _ (.head _)) ?_
  apply weaken sub
  intro x hx
  simp only [List.mem_cons] at hx
  rcases hx with rfl | rfl | rfl | hx
  · exact .tail _ (.tail _ (.head _))
  · exact .head _
  · exact .tail _ (.head _)
  · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hx))))))

def initial : Derives 0 [pair empty] := by
  apply openPair
  apply weaken (zeroUnique (i := 1) (j := 0) (m := 2) (by decide) (by decide))
  simp [List.cons_subset]

def agree {m u v : Nat} {Γ : List Pattern} (hu : u < m) (hv : v < m)
    (a : Pattern.value 0 u ∈ Γ) (b : Pattern.value 0 v ∈ Γ)
    (h : prev.neg ∈ Γ) (k : Derives m (.eq u v :: Γ)) : Derives m Γ := by
  refine .instanceAt ((Pattern.value 0 1).conj
    ((Pattern.value 0 0).conj (Pattern.eq 1 0).neg)).ex u hu h ?_
  refine .instanceAt ((Pattern.value 0 (u+1)).conj
    ((Pattern.value 0 0).conj (Pattern.eq (u+1) 0).neg)) v hv (.head _) ?_
  refine .split (.value 0 u) ((Pattern.value 0 v).conj (Pattern.eq u v).neg) (.head _) ?_ ?_
  · exact .clash _ (.tail _ (.tail _ (.tail _ a))) (.head _)
  · refine .split (.value 0 v) (Pattern.eq u v).neg (.head _) ?_ ?_
    · exact .clash _ (.tail _ (.tail _ (.tail _ (.tail _ b)))) (.head _)
    · refine .doubleNeg (.eq u v) (.head _) (weaken k (keep ?_ _))
      exact fun _ e => .tail _ (.tail _ (.tail _ (.tail _ e)))

/-- Opening both successors adds two predecessor variables. The
negative cut formula is closed, so both lifts leave it unchanged. -/
def advance : Derives 0 [prev.neg, next] := by
  refine weaken (Γ := [next,prev.neg]) ?_ (by simp [List.cons_subset])
  apply openPair
  refine .witness ((Pattern.value 0 0).conj (successor 0 2)) (.head _) ?_
  refine .witness ((Pattern.value 0 0).conj (successor 0 2)) (.tail _ (.tail _ (.head _))) ?_
  refine .unpack (.value 0 0) (successor 0 2) (.head _) ?_
  refine .unpack (.value 0 1) (successor 1 3) (.tail _ (.tail _ (.tail _ (.head _)))) ?_
  refine agree (u := 1) (v := 0) (by decide) (by decide) (.head _) (.tail _ (.tail _ (.head _)))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) ?_
  refine weaken (nextUnique (i := 3) (j := 2) (v := 0) (m := 4) (by decide) (by decide) (by decide) 1) ?_
  simp only [List.cons_subset,List.nil_subset,List.mem_cons,true_or, and_true]
  simp only [or_true, and_self, and_true]
  right; right; right; right; right; right
  exact .tail _ (.tail _ (.tail _ (.head _)))

def counter (i : Term n) := Pattern.code (fun _ => i) Term.numeral prev
def initialScript (n : Nat) := initial.compile (n := n) Term.numeral Term.numeral
def nextScript (i : Term n) := advance.compile (fun _ => i) Term.numeral

def beginRun (b : Term n) (sc : Proof Δ (inScope d g))
    (h : Proof Δ (present g (atomCode (pair empty)))) :
    Proof Δ (segment (initialScript n).program d g b (initialScript n).cost) :=
  (initialScript n).run b (fun i e => False.elim (Nat.not_lt_zero i e)) sc (.cons h .nil)

def advanceRun (b i : Term n) (sc : Proof Δ (inScope d g))
    (h : Proof Δ (present g (negCode (counter i))))
    (witness : Proof Δ (present g (Pattern.code (fun _ => i) Term.numeral next))) :
    Proof Δ (segment (nextScript i).program d g b (nextScript i).cost) :=
  (nextScript i).run b (fun j e => False.elim (Nat.not_lt_zero j e)) sc
    (.cons h (.cons witness .nil))

end Conflict

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
