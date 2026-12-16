import TimeTravelZF.FormulaTransfer
import TimeTravelZF.AuxInput

/-! A checked ZF proof of the translated sentence gives a deduction
of the numerical formula at the original tuple. Specialization binds
the tail first, leaving the first parameter in slot zero. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.ArithTransfer
open F Der Rows ZF.Bisimulation
open TimeTravelZF.Aux.Union (tail)

def params (xs : List Nat) (i : Nat) : Num := count (xs.getD i 0)

theorem consParams (x : Nat) (xs : List Nat) (i : Nat) :
    params (x :: xs) (i+1) = params xs i := by simp [params, List.getD]

def openTuple {m : Nat} {Γ : Ctx} {N : F} (xs : List Nat) (B : ZF.Formula)
    (fixedN : N.lift = N) (deny : N ∈ Γ) (least : leastInductive 0 ∈ Γ)
    (pos : embed (templates.translate (ZF.Omega.specialize xs B)) ∈ Γ)
    (next : ∀ {Δ : Ctx}, Inputs (xs.length+1) m xs.length 0 (params xs) Δ →
      N ∈ Δ → leastInductive xs.length ∈ Δ → embed (templates.translate B) ∈ Δ →
      Der (xs.length+1) m Δ) : Der 1 m Γ := by
  cases xs with
  | nil =>
    exact next ⟨by simp, by simp, by simp⟩ deny least pos
  | cons x xs =>
    refine openTuple xs (.ex (.conj (ZF.Omega.numeral x) B)) fixedN deny least pos ?_
    intro Δ h no l a
    apply openBoth (A := embed (templates.translate (ZF.Omega.numeral x)))
      (B := embed (templates.translate B)) a
    rw [translateNumeral]
    refine cut (fitRep (i := count x) (x := 0) (by simp [countWidth]) (by omega)) ?_
      (readNumeral x (x := 0) (by omega)
        (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..))
    have neg := upMem no
    rw [fixedN] at neg
    refine next ⟨by simp,?_,?_⟩ (List.mem_cons_of_mem _ (tail neg))
      (List.mem_cons_of_mem _ (by rw [List.length_cons, ← leastShift]; exact upTwo l))
      (tail (List.mem_cons_self ..))
    · intro i _
      simp [params, countWidth]
    · intro i hi
      cases i with
      | zero => exact List.mem_cons_self ..
      | succ i =>
        rw [consParams]
        exact List.mem_cons_of_mem _ (by
          rw [← liftRep]
          exact upTwo (h.arg i (Nat.lt_of_succ_lt_succ hi)))

def instanceFormula (A : Signed.Formula) (xs : List Nat) := numeric (params xs) A

def readSentence {Γ : Ctx} (A : Signed.Formula) (xs : List Nat) (scope : A.arity ≤ xs.length)
    (pos : embed (templates.translate (ZF.Omega.sentence A xs)) ∈ Γ)
    (bad : (instanceFormula A xs).neg ∈ Γ) : Der 0 0 Γ := by
  apply openBoth (A := leastInductive 0)
    (B := embed (templates.translate (ZF.Omega.specialize xs (ZF.Omega.translate xs.length A)))) pos
  have fixedN : (instanceFormula A xs).neg.lift = (instanceFormula A xs).neg := by
    simp only [instanceFormula, lift, rename, fixNumeric]
  have deny := upMem bad
  rw [fixedN] at deny
  apply openTuple xs (ZF.Omega.translate xs.length A) fixedN (tail deny)
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  intro Δ h no least a
  exact (formulas A).read h scope (Nat.lt_succ_self _) least a no

open Arithmetic Arithmetic.Stopping Coding

def checkedInstance (p : Nat) (A : Signed.Formula) (xs : List Nat)
    (scope : A.arity ≤ xs.length)
    (ok : Program.checkZF.eval (two p (sentenceCode A xs)) = 1) :
    Der 0 0 [(instanceFormula A xs).neg] := by
  have fit := embed_fits (templates.preservesScope (ZF.Omega.scoped_sentence A xs scope)) 0
  refine cut fit (readSentence A xs scope (List.mem_cons_self ..)
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))) ?_
  refine keep ?_ (reflectionInput p A xs scope ok)
  intro X h
  exact List.mem_cons.mpr (Or.inl (List.mem_singleton.mp h))

end TimeTravelZF.Aux.ArithTransfer
