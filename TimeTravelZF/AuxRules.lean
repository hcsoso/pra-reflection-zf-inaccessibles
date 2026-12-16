import TimeTravelZF.AuxSyntax

/-! The one-sided calculus. The context lists simultaneous assertions
to refute. Every nonlogical leaf names its actual axiom instance. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux
open F

abbrev Ctx := List F

def common (i j : Nat) : F :=
  ex (conj (roof 0) (conj (prec (i+1) 0) (prec (j+1) 0)))

/-- Input C uses [u, parameters]. The defining equivalence uses
[u,p,parameters], with the new object at slot 1. -/
def defineAt (i b : Nat) (C : ZF.Formula) : F :=
  ex (conj (prec (i+1) 0) (conj (prec 0 (b+1))
    (all (iff (mem 0 1) (conj (prec 0 1) ((embed C).rename (ZF.up Nat.succ)))))))

/-- Section 5.1 saves independent return addresses for the two
possible failures of the defining law. The order bound in the forward
direction follows separately from the edge rule. -/
def failures (D : F) : F :=
  conj (ex (conj (mem 0 1) D.neg)).neg
    (ex (conj (prec 0 1) (conj D (mem 0 1).neg))).neg

def insertAt (i b : Nat) (C : ZF.Formula) : F :=
  ex (conj (prec (i+1) 0) (conj (prec 0 (b+1))
    (failures ((embed C).rename (ZF.up Nat.succ)))))

namespace Relation
open ZF
def args (i j r : Nat) := push i (push j (fun k => k+r))
def atPair (A : Formula) (i j r : Nat) := embed (A.rename (args i j r))
end Relation

/-- Equation (3). The matrix has inputs [x,y,parameters]. In both
inner existentials the new order is [y,x,Q,parameters]. -/
def collect (a : Nat) (C : ZF.Formula) : F :=
  let D := Relation.atPair C 1 0 3
  ex (neg (ex (conj (mem 0 (a+2)) (conj (ex D) (neg (ex (conj (mem 0 2) D)))))))

def rawOverlap (a y : Nat) := ex (conj (mem 0 (a+1)) (mem 0 (y+1)))

/-- The consequent of (4). The premise specifies a starting member. -/
def minimal (a : Nat) := ex (conj (mem 0 (a+1)) (rawOverlap (a+1) 0).neg)

def banks := ex (bank 0)

def supply (i : Num) (b : Nat) := ex (conj (mem 0 (b+1)) (row i 0))
def lowerRow (i : Num) (x : Nat) :=
  exN (conj (lt (.var 0) (subTerm nextVar i)) (row (.var 0) x))

/-- In the second test the bound number stays at slot zero. The original
parameters move past the newly chosen minimum. -/
def leastNumber (P : F) :=
  exN (conj P (neg (exN (conj (lt (.var 0) (.var 1)) (P.substN (under nextVar))))))

def predecessor (i : Num) :=
  neg (conj (numEq i .zero).neg (exN (numEq (subTerm nextVar i) (.succ (.var 0)))).neg)

def gap (i j : Num) :=
  exN (numEq (.add (subTerm nextVar i) (.succ (.var 0))) (subTerm nextVar j))

/-- Explicit equation certificates for the elementary number axioms. -/
inductive Calculation (Γ : Ctx) : Num → Num → Type where
  | hyp {a b} : numEq a b ∈ Γ → Calculation Γ a b
  | refl (a) : Calculation Γ a a
  | symm {a b} : Calculation Γ a b → Calculation Γ b a
  | trans {a b c} : Calculation Γ a b → Calculation Γ b c → Calculation Γ a c
  | succ {a b} : Calculation Γ a b → Calculation Γ (.succ a) (.succ b)
  | inject {a b} : Calculation Γ (.succ a) (.succ b) → Calculation Γ a b
  | add {a b c d} : Calculation Γ a b → Calculation Γ c d → Calculation Γ (.add a c) (.add b d)
  | mul {a b c d} : Calculation Γ a b → Calculation Γ c d → Calculation Γ (.mul a c) (.mul b d)
  | addZero (a) : Calculation Γ (.add a .zero) a
  | addSucc (a b) : Calculation Γ (.add a (.succ b)) (.succ (.add a b))
  | mulZero (a) : Calculation Γ (.mul a .zero) .zero
  | mulSucc (a b) : Calculation Γ (.mul a (.succ b)) (.add (.mul a b) a)

inductive Der : Nat → Nat → Ctx → Type where
  | clash {n m Γ A} : A ∈ Γ → F.neg A ∈ Γ → Der n m Γ
  | keep {n m Γ Δ} : (∀ A ∈ Δ, A ∈ Γ) → Der n m Δ → Der n m Γ
  | cut {n m Γ A} : F.Fits n m A → Der n m (A :: Γ) → Der n m (A.neg :: Γ) → Der n m Γ
  | unpack {n m Γ A B} : F.conj A B ∈ Γ → Der n m (A :: B :: Γ) → Der n m Γ
  | split {n m Γ A B} : F.neg (.conj A B) ∈ Γ →
      Der n m (A.neg :: Γ) → Der n m (B.neg :: Γ) → Der n m Γ
  | doubleNeg {n m Γ A} : F.neg (.neg A) ∈ Γ → Der n m (A :: Γ) → Der n m Γ
  | witness {n m Γ A} : F.ex A ∈ Γ → Der (n+1) m (A :: Γ.map F.lift) → Der n m Γ
  | instanceAt {n m Γ A i} : i < n → F.neg (.ex A) ∈ Γ →
      Der n m ((A.inst i).neg :: Γ) → Der n m Γ
  | witnessN {n m Γ A} : F.exN A ∈ Γ → Der n (m+1) (A :: Γ.map F.liftN) → Der n m Γ
  | instanceN {n m Γ A t} : width t ≤ m → F.neg (.exN A) ∈ Γ →
      Der n m ((A.instN t).neg :: Γ) → Der n m Γ
  | trans {n m Γ i j k} : F.prec i j ∈ Γ → F.prec j k ∈ Γ → F.neg (.prec i k) ∈ Γ →
      Der n m Γ
  | edge {n m Γ i j} : F.mem i j ∈ Γ → F.neg (.prec i j) ∈ Γ → Der n m Γ
  | cover {n m Γ i b} : F.roof b ∈ Γ → F.prec i b ∈ Γ → F.neg (.mem i b) ∈ Γ → Der n m Γ
  | eqMember {n m Γ i j b} : F.eq i j ∈ Γ → F.mem j b ∈ Γ → F.neg (.mem i b) ∈ Γ →
      Der n m Γ
  | refl {n m Γ i} : F.neg (.eq i i) ∈ Γ → Der n m Γ
  | eqContainer {n m Γ i j a} : F.eq i j ∈ Γ → F.mem a j ∈ Γ → F.neg (.mem a i) ∈ Γ →
      Der n m Γ
  | eqCoord {n m Γ i j k} : F.eq i j ∈ Γ → F.eq i k ∈ Γ → F.neg (.eq j k) ∈ Γ →
      Der n m Γ
  | commonRoof {n m Γ i j} : (common i j).neg ∈ Γ → Der n m Γ
  | insertFailures {n m Γ i b C} : ZF.Formula.Scoped (n+1) C →
      F.roof b ∈ Γ → F.prec i b ∈ Γ → (insertAt i b C).neg ∈ Γ → Der n m Γ
  | collection {n m Γ a C} : a < n → ZF.Formula.Scoped (n+2) C →
      (collect a C).neg ∈ Γ → Der n m Γ
  | regular {n m Γ x a} : x < n → a < n → F.mem x a ∈ Γ → (minimal a).neg ∈ Γ → Der n m Γ
  | bankExists {n m Γ} : banks.neg ∈ Γ → Der n m Γ
  | bankMember {n m Γ b x} : F.bank b ∈ Γ → F.mem x b ∈ Γ →
      F.neg (.exN (.row (.var 0) x)) ∈ Γ → Der n m Γ
  | bankSupply {n m Γ b i} : width i ≤ m → F.bank b ∈ Γ → (supply i b).neg ∈ Γ → Der n m Γ
  | rowDown {n m Γ x y i} : width i ≤ m → F.row i x ∈ Γ → F.mem y x ∈ Γ →
      (lowerRow i y).neg ∈ Γ → Der n m Γ
  | rowUp {n m Γ x i j} : width j ≤ m → F.row i x ∈ Γ → F.lt j i ∈ Γ →
      (supply j x).neg ∈ Γ → Der n m Γ
  | least {n m Γ P t} : F.Fits n (m+1) P → width t ≤ m → P.instN t ∈ Γ →
      (leastNumber P).neg ∈ Γ → Der n m Γ
  | calculate {n m Γ a b} : Calculation Γ a b → F.neg (.numEq a b) ∈ Γ → Der n m Γ
  | nonzero {n m Γ a} : Calculation Γ (.succ a) .zero → Der n m Γ
  | rowEq {n m Γ a b x} : F.row a x ∈ Γ → Calculation Γ a b →
      F.neg (.row b x) ∈ Γ → Der n m Γ
  | predCases {n m Γ i} : width i ≤ m → (numEq i .zero).neg ∈ Γ →
      (exN (numEq (subTerm nextVar i) (.succ (.var 0)))).neg ∈ Γ → Der n m Γ
  | makeGap {n m Γ i j} : width i ≤ m → width j ≤ m → F.lt i j ∈ Γ →
      (gap i j).neg ∈ Γ → Der n m Γ
  | readGap {n m Γ i j} : width i ≤ m → width j ≤ m → gap i j ∈ Γ →
      (F.lt i j).neg ∈ Γ → Der n m Γ

namespace Der
variable {n m : Nat} {Γ : Ctx}

/-- Introduce an arbitrary object even at object depth zero. -/
def fresh (d : Der (n+1) m (Γ.map F.lift)) : Der n m Γ := by
  refine cut (A := banks) ⟨Nat.zero_le _, Nat.zero_le _⟩ ?_ (bankExists (List.mem_cons_self ..))
  refine witness (A := bank 0) (List.mem_cons_self ..) ?_
  exact keep (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) d

/-- Refute a conjunction with a denied implication as one of its components. -/
def denyImp {A B : F} (h : (A.imp B).neg ∈ Γ)
    (d : Der n m (A :: B.neg :: Γ)) : Der n m Γ := by
  refine doubleNeg h (unpack (List.mem_cons_self ..) ?_)
  refine keep ?_ d
  intro X hx
  simp only [List.mem_cons] at hx ⊢
  exact hx.imp_right (fun q => q.imp_right Or.inr)

def pred {i : Num} (hi : width i ≤ m) (bad : (predecessor i).neg ∈ Γ) : Der n m Γ := by
  unfold predecessor at bad
  apply doubleNeg bad
  apply unpack (List.mem_cons_self ..)
  exact predCases hi (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))

def order {i j : Num} (hi : width i ≤ m) (hj : width j ≤ m)
    (bad : ((F.lt i j).iff (gap i j)).neg ∈ Γ) : Der n m Γ := by
  apply split bad
  · apply denyImp (List.mem_cons_self ..)
    exact makeGap hi hj (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · apply denyImp (List.mem_cons_self ..)
    exact readGap hi hj (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))

/-- Remove an extra condition D from a defining equivalence when C implies D.
The callback sees just the original context, C and the denial of D. -/
def trim {L D C : F} (h : (L.iff (D.conj C)) ∈ Γ) (bad : (L.iff C).neg ∈ Γ)
    (d : Der n m (C :: D.neg :: Γ)) : Der n m Γ := by
  apply unpack h
  apply split (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ bad))
  · apply denyImp (List.mem_cons_self ..)
    apply split (A := L) (B := (D.conj C).neg) (by simp [F.imp])
    · exact clash (A := L) (by simp) (by simp)
    · apply doubleNeg (A := D.conj C) (by simp)
      apply unpack (A := D) (B := C) (by simp)
      exact clash (A := C) (by simp) (by simp)
  · apply denyImp (List.mem_cons_self ..)
    apply split (A := D.conj C) (B := L.neg) (by simp [F.imp])
    · apply split (A := D) (B := C) (by simp)
      · refine keep ?_ d
        intro X hx
        rcases List.mem_cons.mp hx with rfl | hx
        · simp
        rcases List.mem_cons.mp hx with rfl | hx
        · simp
        simp [hx]
      · exact clash (A := C) (by simp) (by simp)
    · exact clash (A := L.neg) (by simp) (by simp)

end Der
end TimeTravelZF.Aux
