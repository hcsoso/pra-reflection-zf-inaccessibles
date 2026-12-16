import TimeTravelZF.LogicalStep

/-! Direct calls at arithmetic leaves. No choice is made on the truth
of a general formula. The numerical branches evaluate only terms. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay
open Game

variable {N pc : Nat} {s : State} {L : Ledger} {check test : EntryTest}
  {P : List Site} {t : Tree} {Γ : Ctx} {xs : Slots} {w : Frame}
  {a b : Num} {e : Evidence} {moves : List Move} {A : F}

def callWith (N : Nat) (s : State) (Γ : Ctx) (xs : Slots) (A : F) (e : Evidence) :
    Option Resumption := do
  let d ← xs[slot A.neg Γ]?
  call N s d.2 e

theorem Active.invoke (h : Active P test N L s t Γ w xs pc)
    (ok : run N (seed N) moves = some s) (no : A.neg ∈ Γ)
    (yes : Valid N (entry P test) L s (onBoard s.now w.rep w.nums A) e) :
    ∃ c, callWith N s Γ xs A e = some c ∧ Delivered N (entry P test) L moves c := by
  obtain ⟨d,read,denial⟩ := slotEvidence h.typed h.valid no
  obtain ⟨c,exec,del⟩ := call_correct ok denial yes
  exact ⟨c,by simp [callWith,read,exec],del⟩

theorem numEq_iff :
    Valid N check L s (onBoard s.now w.rep w.nums (.numEq a b)) e ↔
      a.eval w.nums = b.eval w.nums ∧ e = .atom := by
  simp only [onBoard,actual,close,Expr.read_values]
  constructor
  · generalize a.eval w.nums = i
    generalize b.eval w.nums = j
    intro h
    cases h
    exact ⟨rfl,rfl⟩
  · rintro ⟨eq,rfl⟩
    rw [eq]
    exact .numEq

theorem lt_iff :
    Valid N check L s (onBoard s.now w.rep w.nums (.lt a b)) e ↔
      a.eval w.nums < b.eval w.nums ∧ e = .atom := by
  simp only [onBoard,actual,close,Expr.read_values]
  constructor
  · intro h
    cases h with
    | lt h => exact ⟨h,rfl⟩
  · rintro ⟨lt,rfl⟩
    exact .lt lt

theorem number_iff :
    Valid N check L s (onBoard s.now w.rep w.nums A.exN) e ↔
      ∃ n d, e = .number n d ∧
        Valid N check L s (onBoard s.now w.rep (n :: w.nums) A) d := by
  let B := close (Ref.point ∘ point s.now ∘ w.rep) (Expr.protect (Expr.values w.nums)) A
  have opened (n : Nat) : B.openNum 0 n = onBoard s.now w.rep (n :: w.nums) A :=
    actual_exN (point s.now ∘ w.rep) w.nums A rfl n
  change Valid N check L s (.exN B) e ↔ _
  constructor
  · intro h
    cases h with
    | @exN _ _ n _ d h => exact ⟨n,d,rfl,by rw [← opened]; exact h⟩
  · rintro ⟨n,d,rfl,h⟩
    exact .exN (by rw [opened]; exact h)

theorem Active.equations (h : Active P test N L s t Γ w xs pc) {q : Equation}
    (checked : q.check Γ a b = true) : a.eval w.nums = b.eval w.nums := by
  apply q.sound checked
  intro i j mem
  obtain ⟨_,_,v⟩ := slotEvidence h.typed h.valid mem
  exact (numEq_iff.mp v).1

def predFormula (a : Num) := F.exN (.numEq (subTerm nextVar a) (.succ (.var 0)))

def numericCall (N : Nat) (s : State) (Γ : Ctx) (xs : Slots) (w : Frame) :
    Tree → Option Resumption
  | .calculate a b _ => callWith N s Γ xs (.numEq a b) .atom
  | .rowEq a b i _ => do
    let v ← xs[slot (.row a i) Γ]?
    callWith N s Γ xs (.row b i) v.2
  | .predCases a =>
    match a.eval w.nums with
    | 0 => callWith N s Γ xs (.numEq a .zero) .atom
    | n+1 => callWith N s Γ xs (predFormula a) (.number n .atom)
  | .makeGap a b =>
    callWith N s Γ xs (gap a b) (.number (b.eval w.nums - a.eval w.nums - 1) .atom)
  | .readGap a b => callWith N s Γ xs (.lt a b) .atom
  | _ => none

def ArithmeticLeaf : Tree → Prop
  | .calculate .. | .nonzero .. | .rowEq .. | .predCases .. | .makeGap .. | .readGap .. => True
  | _ => False

theorem numeric_correct (ok : run N (seed N) moves = some s)
    (h : Active P test N L s t Γ w xs pc) (leaf : ArithmeticLeaf t) :
    ∃ c, numericCall N s Γ xs w t = some c ∧ Delivered N (entry P test) L moves c := by
  have valid := h.checked
  cases t <;> try exact False.elim leaf
  all_goals simp only [Tree.check,Bool.and_eq_true,containsAt_iff] at valid
  case calculate =>
    exact h.invoke ok valid.2 (numEq_iff.mpr ⟨h.equations valid.1,rfl⟩)
  case nonzero =>
    have eq := h.equations valid
    simp [Signed.Term.eval] at eq
  case rowEq a b i q =>
    obtain ⟨d,read,cert⟩ := slotEvidence h.typed h.valid valid.1.1
    have eq : onBoard s.now w.rep w.nums (.row a i) = onBoard s.now w.rep w.nums (.row b i) := by
      simp only [onBoard,actual,close,Expr.read_values,h.equations valid.1.2]
    rw [eq] at cert
    rw [numericCall,read]
    exact h.invoke ok valid.2 cert
  case predCases a =>
    rw [numericCall]
    cases eq : a.eval w.nums with
    | zero => exact h.invoke ok valid.1.2 (numEq_iff.mpr ⟨eq,rfl⟩)
    | succ n =>
      apply h.invoke ok valid.2
      apply number_iff.mpr
      refine ⟨n,.atom,rfl,?_⟩
      apply (numEq_iff (w := w.numCons n)).mpr
      exact ⟨by change (subTerm nextVar a).eval (n :: w.nums) = n+1; rw [evalNext,eq],rfl⟩
  case makeGap a b =>
    obtain ⟨_,_,cert⟩ := slotEvidence h.typed h.valid valid.1.2
    have lt := (lt_iff.mp cert).1
    let n := b.eval w.nums - a.eval w.nums - 1
    rw [numericCall]
    apply h.invoke ok valid.2
    apply number_iff.mpr
    refine ⟨n,.atom,rfl,?_⟩
    apply (numEq_iff (w := w.numCons n)).mpr
    refine ⟨?_,rfl⟩
    change (subTerm nextVar a).eval (n :: w.nums) + (n+1) =
      (subTerm nextVar b).eval (n :: w.nums)
    rw [evalNext,evalNext]
    unfold n
    omega
  case readGap a b =>
    obtain ⟨_,_,cert⟩ := slotEvidence h.typed h.valid valid.1.2
    obtain ⟨n,d,_,value⟩ := number_iff.mp cert
    have eq := ((numEq_iff (w := w.numCons n) (a := .add (subTerm nextVar a) (.succ (.var 0)))
      (b := subTerm nextVar b)).mp value).1
    exact h.invoke ok valid.2 (lt_iff.mpr ⟨(gapWitness a b w.nums).mpr ⟨n,eq⟩,rfl⟩)

end TimeTravelZF.Aux.Replay
