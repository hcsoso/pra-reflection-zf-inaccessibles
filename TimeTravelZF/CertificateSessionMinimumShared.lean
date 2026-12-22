import TimeTravelZF.CertificateParameterPlug
import TimeTravelZF.CertificateUnaryChannels

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Pattern (Slots extend)
variable {n m j d : Nat} {S T : Slot n}

/-- Trial markers may change. These are precisely the original
    channels that the two frames share. -/
structure Shared (S T : Slot n) : Prop where
  arity : S.arity = T.arity
  three : ∀ i, i < 3 → S.symbols i = T.symbols i
  physical : ∀ i, 7 ≤ i → i < 9 → S.unarySymbols i = T.unarySymbols i
  one : ∀ i, i < 5 → S.unarySymbols i = T.unarySymbols i

namespace Shared
variable (h : Shared S T)

def Keeps (S T : Slot n) (u : Term m) := ∀ σ, S.expr σ u = T.expr σ u
def Preserves (S T : Slot n) (A : Formula m) := ∀ σ, S.form σ A = T.form σ A

theorem app {f : Program j} {xs : Fin j → Term m}
    (e : S.code f = T.code f) (v : ∀ i, Keeps S T (xs i)) : Keeps S T (.app f xs) := by
  intro σ
  simp only [expr,e,show (fun i => S.expr σ (xs i)) = (fun i => T.expr σ (xs i))
    from funext (fun i => v i σ)]

theorem args {xs : Fin j → Term m} (v : ∀ i, Keeps S T (xs i)) (σ : Fin m → Term n) :
    S.tuple σ xs = T.tuple σ xs :=
  congrArg Pattern.args (funext (fun i => v i σ))

include h

theorem aux (i : Fin S.arity) (lt : i.val < 2) :
    S.code (S.auxiliary i) = T.code (S.auxiliary i) := by
  rw [replaceAuxiliary,auxiliary,code,ite_eq_left (show T.marked 3 S.arity from ⟨rfl,h.arity⟩)]
  exact h.three (i.val+1) (by omega)

theorem unary (f : Program S.arity) (lt : channel f < 5) :
    S.code (unaryMark f) = T.code (unaryMark f) := by
  rw [markCode,unaryMark,code,recOutput,← h.arity,baseTag]
  exact congrArg RootCode.gate (h.one _ lt)

theorem scan : S.code (marker S.arity) = T.code (marker S.arity) := by
  rw [replaceMarker,marker,code,ite_eq_left (show T.marked 3 S.arity from ⟨rfl,h.arity⟩)]
  exact h.three 0 (by decide)

theorem comp {f : Program j} {xs : Arguments m j} (small : j < S.arity)
    (a : S.code f = T.code f) (b : S.many xs = T.many xs) :
    S.code (.comp f xs) = T.code (.comp f xs) := by
  have left : ¬S.marked m j := fun e => Nat.ne_of_lt small e.2
  have right : ¬T.marked m j := fun e => Nat.ne_of_lt small (e.2.trans h.arity.symm)
  rw [code,code,ite_eq_right left,ite_eq_right right,a,b]


theorem fixed (f : Program m) : peak f < S.arity → S.code f = T.code f := by
  refine Program.rec (motive_1 := fun _ u => peak u < S.arity → S.code u = T.code u)
    (motive_2 := fun _ _ us => peaks us < S.arity → S.many us = T.many us)
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ (fun _ => rfl) ?_ f
  · intro j l g xs ih jh small
    rw [peak] at small
    obtain ⟨a,b⟩ := Nat.max_lt.mp small
    exact h.comp a (ih (Nat.max_lt.mp b).1) (jh (Nat.max_lt.mp b).2)
  · intro j g q ih jh small
    rw [peak] at small
    obtain ⟨a,b⟩ := Nat.max_lt.mp small
    have u := belowRec a
    have v : unmarkedBase T.arity g := h.arity ▸ u
    rw [S.recCode g q u,T.recCode g q v,ih a,jh b]
  · intro j l g xs ih jh small
    rw [peaks] at small
    obtain ⟨a,b⟩ := Nat.max_lt.mp small
    rw [many,many,ih a,jh b]

theorem term (u : Term m) (small : termPeak u < S.arity) : Keeps S T u := by
  induction u with
  | var => exact fun _ => rfl
  | app f xs ih =>
    rw [termPeak] at small
    obtain ⟨a,b⟩ := Nat.max_lt.mp small
    exact app (h.fixed f a) (fun i => ih i (Nat.lt_of_le_of_lt (below (fun k => termPeak (xs k)) i) b))

set_option maxHeartbeats 400000 in
theorem form (A : Formula m) (small : formulaPeak A < S.arity) : Preserves S T A := by
  induction A with
  | falsum =>
    intro σ
    simp only [Slot.form,Template.Encoding.form]
  | eq x y =>
    rw [formulaPeak] at small
    obtain ⟨a,b⟩ := Nat.max_lt.mp small
    intro σ
    have z := congr (congrArg equals (h.term x a (σ 0))) (h.term y b (σ 0))
    simp only [Slot.form,Template.Encoding.form]
    exact z
  | imp x y ih jh =>
    rw [formulaPeak] at small
    obtain ⟨a,b⟩ := Nat.max_lt.mp small
    intro σ
    have z := congr (congrArg arrow (ih a σ)) (jh b σ)
    simp only [Slot.form,Template.Encoding.form]
    exact z
  | conj x y ih jh =>
    rw [formulaPeak] at small
    obtain ⟨a,b⟩ := Nat.max_lt.mp small
    intro σ
    have z := congr (congrArg Assembly.conj (ih a σ)) (jh b σ)
    simp only [Slot.form,Template.Encoding.form]
    exact z
  | all x ih =>
    rw [formulaPeak] at small
    intro σ
    have z := congrArg TimeTravelZF.Arithmetic.Certificate.bind (ih small (extend σ))
    simp only [Slot.form,Template.Encoding.form]
    exact z
  | ex x ih =>
    rw [formulaPeak] at small
    intro σ
    have z := congrArg Maximal.existsCode (ih small (extend σ))
    simp only [Slot.form,Template.Encoding.form]
    exact z

end Shared
end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot