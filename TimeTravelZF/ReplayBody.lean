import TimeTravelZF.ReplayTerm

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay
open ZF

inductive Ref where
  | bound (i : Nat)
  | point (v : Nat)
  deriving DecidableEq

def Ref.shift : Ref → Ref
  | .bound i => .bound (i+1)
  | .point v => .point v

def Ref.protect (ρ : Nat → Ref) := push (.bound 0) (Ref.shift ∘ ρ)

theorem Ref.protect_up (ρ : Nat → Ref) (σ : Nat → Nat) :
    protect ρ ∘ up σ = protect (ρ ∘ σ) := by
  funext i
  cases i <;> rfl

def Ref.fill (d v : Nat) : Ref → Ref
  | .bound i => if i = d then .point v else .bound i
  | .point x => .point x

theorem Ref.fill_protect (d v : Nat) (ρ : Nat → Ref) :
    fill (d+1) v ∘ protect ρ = protect (fill d v ∘ ρ) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    change fill (d+1) v (ρ i).shift = (fill d v (ρ i)).shift
    cases ρ i with
    | point => rfl
    | bound j => by_cases h : j = d <;> simp [fill, shift, h]

inductive Body where
  | eq (i : Ref) (j : Ref)
  | mem (i : Ref) (j : Ref)
  | prec (i : Ref) (j : Ref)
  | roof (i : Ref)
  | bank (i : Ref)
  | row (a : Expr) (i : Ref)
  | numEq (a : Expr) (b : Expr)
  | lt (a : Expr) (b : Expr)
  | neg (A : Body)
  | conj (A : Body) (B : Body)
  | ex (A : Body)
  | exN (A : Body)
  deriving DecidableEq

def close (ρ : Nat → Ref) (ν : Nat → Expr) : F → Body
  | .eq i j => .eq (ρ i) (ρ j)
  | .mem i j => .mem (ρ i) (ρ j)
  | .prec i j => .prec (ρ i) (ρ j)
  | .roof i => .roof (ρ i)
  | .bank i => .bank (ρ i)
  | .row a i => .row (Expr.read ν a) (ρ i)
  | .numEq a b => .numEq (Expr.read ν a) (Expr.read ν b)
  | .lt a b => .lt (Expr.read ν a) (Expr.read ν b)
  | .neg A => .neg (close ρ ν A)
  | .conj A B => .conj (close ρ ν A) (close ρ ν B)
  | .ex A => .ex (close (Ref.protect ρ) ν A)
  | .exN A => .exN (close ρ (Expr.protect ν) A)

theorem close_rename (ρ : Nat → Ref) (ν : Nat → Expr) (σ : Nat → Nat) (A : F) :
    close ρ ν (A.rename σ) = close (ρ ∘ σ) ν A := by
  induction A generalizing ρ ν σ <;>
    simp only [F.rename, close, *, Ref.protect_up, Function.comp_apply]

theorem close_sub (ρ : Nat → Ref) (ν : Nat → Expr) (σ : Nat → Num) (A : F) :
    close ρ ν (A.substN σ) = close ρ (Expr.read ν ∘ σ) A := by
  induction A generalizing ρ ν σ <;>
    simp only [F.substN, close, *, Expr.read_sub, Expr.protect_sub]

def Body.openObj (d v : Nat) : Body → Body
  | .eq i j => .eq (Ref.fill d v i) (Ref.fill d v j)
  | .mem i j => .mem (Ref.fill d v i) (Ref.fill d v j)
  | .prec i j => .prec (Ref.fill d v i) (Ref.fill d v j)
  | .roof i => .roof (Ref.fill d v i)
  | .bank i => .bank (Ref.fill d v i)
  | .row a i => .row a (Ref.fill d v i)
  | .numEq a b => .numEq a b
  | .lt a b => .lt a b
  | .neg A => .neg (openObj d v A)
  | .conj A B => .conj (openObj d v A) (openObj d v B)
  | .ex A => .ex (openObj (d+1) v A)
  | .exN A => .exN (openObj d v A)

def Body.openNum (d n : Nat) : Body → Body
  | .eq i j => .eq i j
  | .mem i j => .mem i j
  | .prec i j => .prec i j
  | .roof i => .roof i
  | .bank i => .bank i
  | .row a i => .row (Expr.fill d n a) i
  | .numEq a b => .numEq (Expr.fill d n a) (Expr.fill d n b)
  | .lt a b => .lt (Expr.fill d n a) (Expr.fill d n b)
  | .neg A => .neg (openNum d n A)
  | .conj A B => .conj (openNum d n A) (openNum d n B)
  | .ex A => .ex (openNum d n A)
  | .exN A => .exN (openNum (d+1) n A)

theorem openObj_close (d v : Nat) (ρ : Nat → Ref) (ν : Nat → Expr) (A : F) :
    (close ρ ν A).openObj d v = close (Ref.fill d v ∘ ρ) ν A := by
  induction A generalizing d ρ ν <;>
    simp only [close, Body.openObj, *, Ref.fill_protect, Function.comp_apply]

theorem openNum_close (d n : Nat) (ρ : Nat → Ref) (ν : Nat → Expr) (A : F) :
    (close ρ ν A).openNum d n = close ρ (Expr.fill d n ∘ ν) A := by
  induction A generalizing d ρ ν <;>
    simp only [close, Body.openNum, *, Expr.fill_read, Expr.fill_protect]

def actual (ρ : Nat → Nat) (ns : List Nat) := close (Ref.point ∘ ρ) (Expr.values ns)

theorem actual_lift (ρ : Nat → Nat) (ns : List Nat) (v : Nat) (A : F) :
    actual (push v ρ) ns A.lift = actual ρ ns A := by
  unfold actual F.lift
  rw [close_rename]
  rfl

theorem actual_liftN (ρ : Nat → Nat) (ns : List Nat) (n : Nat) (A : F) :
    actual ρ (n :: ns) A.liftN = actual ρ ns A := by
  unfold actual F.liftN
  rw [close_sub]
  rfl

theorem actual_inst (ρ : Nat → Nat) (ns : List Nat) (i : Nat) (A : F) :
    actual ρ ns (A.inst i) = actual (push (ρ i) ρ) ns A := by
  unfold actual F.inst
  rw [close_rename]
  have h : (Ref.point ∘ ρ) ∘ push i id = Ref.point ∘ push (ρ i) ρ := by
    funext j
    cases j <;> rfl
  rw [h]

theorem actual_instN (ρ : Nat → Nat) (ns : List Nat) (t : Num) (A : F) :
    actual ρ ns (A.instN t) = actual ρ (t.eval ns :: ns) A := by
  unfold actual F.instN
  rw [close_sub]
  have h : Expr.read (Expr.values ns) ∘ push t Signed.Term.var =
      Expr.values (t.eval ns :: ns) := by
    funext j
    cases j with
    | zero => exact Expr.read_values ns t
    | succ => rfl
  rw [h]

theorem actual_ex (ρ : Nat → Nat) (ns : List Nat) (A : F) {B : Body}
    (h : actual ρ ns A.ex = .ex B) (v : Nat) :
    B.openObj 0 v = actual (push v ρ) ns A := by
  simp only [actual, close, Body.ex.injEq] at h
  rw [← h, openObj_close]
  have e : Ref.fill 0 v ∘ Ref.protect (Ref.point ∘ ρ) = Ref.point ∘ push v ρ := by
    funext j
    cases j <;> rfl
  rw [e]
  rfl

theorem actual_exN (ρ : Nat → Nat) (ns : List Nat) (A : F) {B : Body}
    (h : actual ρ ns A.exN = .exN B) (n : Nat) :
    B.openNum 0 n = actual ρ (n :: ns) A := by
  simp only [actual, close, Body.exN.injEq] at h
  rw [← h, openNum_close]
  have e : Expr.fill 0 n ∘ Expr.protect (Expr.values ns) = Expr.values (n :: ns) := by
    funext j
    cases j <;> rfl
  rw [e]
  rfl

end TimeTravelZF.Aux.Replay
