import TimeTravelZF.EvidenceSlots
import TimeTravelZF.EquationTree

/-! The unindexed proof tree stores syntax and subtrees only. Starting
from a sequent, the checker computes each premise and all its binder
depths. It uses a deterministic slot lookup for every assumption. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux
open F

inductive Tree where
  | clash (A : F)
  | keep (Δ : Ctx) (l : Tree)
  | cut (A : F) (l : Tree) (r : Tree)
  | unpack (A : F) (B : F) (l : Tree)
  | split (A : F) (B : F) (l : Tree) (r : Tree)
  | doubleNeg (A : F) (l : Tree)
  | witness (A : F) (l : Tree)
  | instanceAt (A : F) (i : Nat) (l : Tree)
  | witnessN (A : F) (l : Tree)
  | instanceN (A : F) (t : Num) (l : Tree)
  | trans (i : Nat) (j : Nat) (k : Nat)
  | edge (i : Nat) (j : Nat)
  | cover (i : Nat) (b : Nat)
  | eqMember (i : Nat) (j : Nat) (b : Nat)
  | refl (i : Nat)
  | eqContainer (i : Nat) (j : Nat) (a : Nat)
  | eqCoord (i : Nat) (j : Nat) (k : Nat)
  | commonRoof (i : Nat) (j : Nat)
  | insertFailures (i : Nat) (b : Nat) (C : ZF.Formula)
  | collection (a : Nat) (C : ZF.Formula)
  | regular (x : Nat) (a : Nat)
  | bankExists
  | bankMember (b : Nat) (x : Nat)
  | bankSupply (b : Nat) (i : Num)
  | rowDown (x : Nat) (y : Nat) (i : Num)
  | rowUp (x : Nat) (i : Num) (j : Num)
  | least (P : F) (t : Num)
  | calculate (a : Num) (b : Num) (e : Equation)
  | nonzero (a : Num) (e : Equation)
  | rowEq (a : Num) (b : Num) (x : Nat) (e : Equation)
  | predCases (i : Num)
  | makeGap (i : Num) (j : Num)
  | readGap (i : Num) (j : Num)

def Der.erase : {n m : Nat} → {Γ : Ctx} → Der n m Γ → Tree
  | _, _, _, @Der.clash _ _ _ A _ _ => .clash A
  | _, _, _, @Der.keep _ _ _ Δ _ l => .keep Δ l.erase
  | _, _, _, @Der.cut _ _ _ A _ l r => .cut A l.erase r.erase
  | _, _, _, @Der.unpack _ _ _ A B _ l => .unpack A B l.erase
  | _, _, _, @Der.split _ _ _ A B _ l r => .split A B l.erase r.erase
  | _, _, _, @Der.doubleNeg _ _ _ A _ l => .doubleNeg A l.erase
  | _, _, _, @Der.witness _ _ _ A _ l => .witness A l.erase
  | _, _, _, @Der.instanceAt _ _ _ A i _ _ l => .instanceAt A i l.erase
  | _, _, _, @Der.witnessN _ _ _ A _ l => .witnessN A l.erase
  | _, _, _, @Der.instanceN _ _ _ A t _ _ l => .instanceN A t l.erase
  | _, _, _, @Der.trans _ _ _ i j k _ _ _ => .trans i j k
  | _, _, _, @Der.edge _ _ _ i j _ _ => .edge i j
  | _, _, _, @Der.cover _ _ _ i b _ _ _ => .cover i b
  | _, _, _, @Der.eqMember _ _ _ i j b _ _ _ => .eqMember i j b
  | _, _, _, @Der.refl _ _ _ i _ => .refl i
  | _, _, _, @Der.eqContainer _ _ _ i j a _ _ _ => .eqContainer i j a
  | _, _, _, @Der.eqCoord _ _ _ i j k _ _ _ => .eqCoord i j k
  | _, _, _, @Der.commonRoof _ _ _ i j _ => .commonRoof i j
  | _, _, _, @Der.insertFailures _ _ _ i b C _ _ _ _ => .insertFailures i b C
  | _, _, _, @Der.collection _ _ _ a C _ _ _ => .collection a C
  | _, _, _, @Der.regular _ _ _ x a _ _ _ _ => .regular x a
  | _, _, _, @Der.bankExists _ _ _ _ => .bankExists
  | _, _, _, @Der.bankMember _ _ _ b x _ _ _ => .bankMember b x
  | _, _, _, @Der.bankSupply _ _ _ b i _ _ _ => .bankSupply b i
  | _, _, _, @Der.rowDown _ _ _ x y i _ _ _ _ => .rowDown x y i
  | _, _, _, @Der.rowUp _ _ _ x i j _ _ _ _ => .rowUp x i j
  | _, _, _, @Der.least _ _ _ P t _ _ _ _ => .least P t
  | _, _, _, @Der.calculate _ _ _ a b e _ => .calculate a b e.erase
  | _, _, _, @Der.nonzero _ _ _ a e => .nonzero a e.erase
  | _, _, _, @Der.rowEq _ _ _ a b x _ e _ => .rowEq a b x e.erase
  | _, _, _, @Der.predCases _ _ _ i _ _ _ => .predCases i
  | _, _, _, @Der.makeGap _ _ _ i j _ _ _ _ => .makeGap i j
  | _, _, _, @Der.readGap _ _ _ i j _ _ _ _ => .readGap i j

private instance fitsDec (n m : Nat) (A : F) : Decidable (F.Fits n m A) :=
  inferInstanceAs (Decidable (A.obj ≤ n ∧ A.num ≤ m))

def Tree.check : Tree → Nat → Nat → Ctx → Bool
  | .clash A, _, _, Γ =>
    containsAt Γ (A) &&
    containsAt Γ (F.neg A)
  | .keep Δ l, n, m, Γ =>
    selectable Γ Δ &&
    check l n m Δ
  | .cut A l r, n, m, Γ =>
    decide (F.Fits n m A) &&
    check l n m (A :: Γ) &&
    check r n m (A.neg :: Γ)
  | .unpack A B l, n, m, Γ =>
    containsAt Γ (F.conj A B) &&
    check l n m (A :: B :: Γ)
  | .split A B l r, n, m, Γ =>
    containsAt Γ (F.neg (.conj A B)) &&
    check l n m (A.neg :: Γ) &&
    check r n m (B.neg :: Γ)
  | .doubleNeg A l, n, m, Γ =>
    containsAt Γ (F.neg (.neg A)) &&
    check l n m (A :: Γ)
  | .witness A l, n, m, Γ =>
    containsAt Γ (F.ex A) &&
    check l (n+1) m (A :: Γ.map F.lift)
  | .instanceAt A i l, n, m, Γ =>
    decide (i < n) &&
    containsAt Γ (F.neg (.ex A)) &&
    check l n m ((A.inst i).neg :: Γ)
  | .witnessN A l, n, m, Γ =>
    containsAt Γ (F.exN A) &&
    check l n (m+1) (A :: Γ.map F.liftN)
  | .instanceN A t l, n, m, Γ =>
    decide (width t ≤ m) &&
    containsAt Γ (F.neg (.exN A)) &&
    check l n m ((A.instN t).neg :: Γ)
  | .trans i j k, _, _, Γ =>
    containsAt Γ (F.prec i j) &&
    containsAt Γ (F.prec j k) &&
    containsAt Γ (F.neg (.prec i k))
  | .edge i j, _, _, Γ =>
    containsAt Γ (F.mem i j) &&
    containsAt Γ (F.neg (.prec i j))
  | .cover i b, _, _, Γ =>
    containsAt Γ (F.roof b) &&
    containsAt Γ (F.prec i b) &&
    containsAt Γ (F.neg (.mem i b))
  | .eqMember i j b, _, _, Γ =>
    containsAt Γ (F.eq i j) &&
    containsAt Γ (F.mem j b) &&
    containsAt Γ (F.neg (.mem i b))
  | .refl i, _, _, Γ =>
    containsAt Γ (F.neg (.eq i i))
  | .eqContainer i j a, _, _, Γ =>
    containsAt Γ (F.eq i j) &&
    containsAt Γ (F.mem a j) &&
    containsAt Γ (F.neg (.mem a i))
  | .eqCoord i j k, _, _, Γ =>
    containsAt Γ (F.eq i j) &&
    containsAt Γ (F.eq i k) &&
    containsAt Γ (F.neg (.eq j k))
  | .commonRoof i j, _, _, Γ =>
    containsAt Γ ((common i j).neg)
  | .insertFailures i b C, n, _, Γ =>
    decide (ZF.Formula.Scoped (n+1) C) &&
    containsAt Γ (F.roof b) &&
    containsAt Γ (F.prec i b) &&
    containsAt Γ ((insertAt i b C).neg)
  | .collection a C, n, _, Γ =>
    decide (a < n) &&
    decide (ZF.Formula.Scoped (n+2) C) &&
    containsAt Γ ((collect a C).neg)
  | .regular x a, n, _, Γ =>
    decide (x < n) &&
    decide (a < n) &&
    containsAt Γ (F.mem x a) &&
    containsAt Γ ((minimal a).neg)
  | .bankExists, _, _, Γ =>
    containsAt Γ (banks.neg)
  | .bankMember b x, _, _, Γ =>
    containsAt Γ (F.bank b) &&
    containsAt Γ (F.mem x b) &&
    containsAt Γ (F.neg (.exN (.row (.var 0) x)))
  | .bankSupply b i, _, m, Γ =>
    decide (width i ≤ m) &&
    containsAt Γ (F.bank b) &&
    containsAt Γ ((supply i b).neg)
  | .rowDown x y i, _, m, Γ =>
    decide (width i ≤ m) &&
    containsAt Γ (F.row i x) &&
    containsAt Γ (F.mem y x) &&
    containsAt Γ ((lowerRow i y).neg)
  | .rowUp x i j, _, m, Γ =>
    decide (width j ≤ m) &&
    containsAt Γ (F.row i x) &&
    containsAt Γ (F.lt j i) &&
    containsAt Γ ((supply j x).neg)
  | .least P t, n, m, Γ =>
    decide (F.Fits n (m+1) P) &&
    decide (width t ≤ m) &&
    containsAt Γ (P.instN t) &&
    containsAt Γ ((leastNumber P).neg)
  | .calculate a b e, _, _, Γ =>
    e.check Γ a b &&
    containsAt Γ (F.neg (.numEq a b))
  | .nonzero a e, _, _, Γ =>
    e.check Γ (.succ a) .zero
  | .rowEq a b x e, _, _, Γ =>
    containsAt Γ (F.row a x) &&
    e.check Γ a b &&
    containsAt Γ (F.neg (.row b x))
  | .predCases i, _, m, Γ =>
    decide (width i ≤ m) &&
    containsAt Γ ((numEq i .zero).neg) &&
    containsAt Γ ((exN (numEq (subTerm nextVar i) (.succ (.var 0)))).neg)
  | .makeGap i j, _, m, Γ =>
    decide (width i ≤ m) &&
    decide (width j ≤ m) &&
    containsAt Γ (F.lt i j) &&
    containsAt Γ ((gap i j).neg)
  | .readGap i j, _, m, Γ =>
    decide (width i ≤ m) &&
    decide (width j ≤ m) &&
    containsAt Γ (gap i j) &&
    containsAt Γ ((F.lt i j).neg)

theorem Der.checked {n m : Nat} {Γ : Ctx} (d : Der n m Γ) :
    d.erase.check n m Γ = true := by
  induction d <;> simp_all only [erase, Tree.check, Bool.and_eq_true, containsAt_iff,
    selectable_iff, decide_eq_true_eq, Calculation.checked, and_self]
  case keep => simp

def Tree.restore (t : Tree) {n m : Nat} {Γ : Ctx} (h : t.check n m Γ = true) :
    Der n m Γ := by
  cases t <;> simp only [Tree.check, Bool.and_eq_true] at h
  case clash A =>
    exact .clash (containsAt_iff.mp h.1) (containsAt_iff.mp h.2)
  case keep Δ l =>
    exact .keep (selectable_iff.mp h.1) (restore l h.2)
  case cut A l r =>
    exact .cut (of_decide_eq_true h.1.1) (restore l h.1.2) (restore r h.2)
  case unpack A B l =>
    exact .unpack (containsAt_iff.mp h.1) (restore l h.2)
  case split A B l r =>
    exact .split (containsAt_iff.mp h.1.1) (restore l h.1.2) (restore r h.2)
  case doubleNeg A l =>
    exact .doubleNeg (containsAt_iff.mp h.1) (restore l h.2)
  case witness A l =>
    exact .witness (containsAt_iff.mp h.1) (restore l h.2)
  case instanceAt A i l =>
    exact .instanceAt (of_decide_eq_true h.1.1) (containsAt_iff.mp h.1.2) (restore l h.2)
  case witnessN A l =>
    exact .witnessN (containsAt_iff.mp h.1) (restore l h.2)
  case instanceN A t l =>
    exact .instanceN (of_decide_eq_true h.1.1) (containsAt_iff.mp h.1.2) (restore l h.2)
  case trans i j k =>
    exact .trans (containsAt_iff.mp h.1.1) (containsAt_iff.mp h.1.2) (containsAt_iff.mp h.2)
  case edge i j =>
    exact .edge (containsAt_iff.mp h.1) (containsAt_iff.mp h.2)
  case cover i b =>
    exact .cover (containsAt_iff.mp h.1.1) (containsAt_iff.mp h.1.2) (containsAt_iff.mp h.2)
  case eqMember i j b =>
    exact .eqMember (containsAt_iff.mp h.1.1) (containsAt_iff.mp h.1.2) (containsAt_iff.mp h.2)
  case refl i =>
    exact .refl (containsAt_iff.mp h)
  case eqContainer i j a =>
    exact .eqContainer (containsAt_iff.mp h.1.1) (containsAt_iff.mp h.1.2) (containsAt_iff.mp h.2)
  case eqCoord i j k =>
    exact .eqCoord (containsAt_iff.mp h.1.1) (containsAt_iff.mp h.1.2) (containsAt_iff.mp h.2)
  case commonRoof i j =>
    exact .commonRoof (containsAt_iff.mp h)
  case insertFailures i b C =>
    exact .insertFailures (of_decide_eq_true h.1.1.1) (containsAt_iff.mp h.1.1.2) (containsAt_iff.mp h.1.2) (containsAt_iff.mp h.2)
  case collection a C =>
    exact .collection (of_decide_eq_true h.1.1) (of_decide_eq_true h.1.2) (containsAt_iff.mp h.2)
  case regular x a =>
    exact .regular (of_decide_eq_true h.1.1.1) (of_decide_eq_true h.1.1.2) (containsAt_iff.mp h.1.2) (containsAt_iff.mp h.2)
  case bankExists =>
    exact .bankExists (containsAt_iff.mp h)
  case bankMember b x =>
    exact .bankMember (containsAt_iff.mp h.1.1) (containsAt_iff.mp h.1.2) (containsAt_iff.mp h.2)
  case bankSupply b i =>
    exact .bankSupply (of_decide_eq_true h.1.1) (containsAt_iff.mp h.1.2) (containsAt_iff.mp h.2)
  case rowDown x y i =>
    exact .rowDown (of_decide_eq_true h.1.1.1) (containsAt_iff.mp h.1.1.2) (containsAt_iff.mp h.1.2) (containsAt_iff.mp h.2)
  case rowUp x i j =>
    exact .rowUp (of_decide_eq_true h.1.1.1) (containsAt_iff.mp h.1.1.2) (containsAt_iff.mp h.1.2) (containsAt_iff.mp h.2)
  case least P t =>
    exact .least (of_decide_eq_true h.1.1.1) (of_decide_eq_true h.1.1.2) (containsAt_iff.mp h.1.2) (containsAt_iff.mp h.2)
  case calculate a b e =>
    exact .calculate (e.restore h.1) (containsAt_iff.mp h.2)
  case nonzero a e =>
    exact .nonzero (e.restore h)
  case rowEq a b x e =>
    exact .rowEq (containsAt_iff.mp h.1.1) (e.restore h.1.2) (containsAt_iff.mp h.2)
  case predCases i =>
    exact .predCases (of_decide_eq_true h.1.1) (containsAt_iff.mp h.1.2) (containsAt_iff.mp h.2)
  case makeGap i j =>
    exact .makeGap (of_decide_eq_true h.1.1.1) (of_decide_eq_true h.1.1.2) (containsAt_iff.mp h.1.2) (containsAt_iff.mp h.2)
  case readGap i j =>
    exact .readGap (of_decide_eq_true h.1.1.1) (of_decide_eq_true h.1.1.2) (containsAt_iff.mp h.1.2) (containsAt_iff.mp h.2)

theorem Tree.exactly (n m : Nat) (Γ : Ctx) :
    (∃ t : Tree, t.check n m Γ = true) ↔ Nonempty (Der n m Γ) := by
  constructor
  · rintro ⟨t,h⟩
    exact ⟨t.restore h⟩
  · rintro ⟨d⟩
    exact ⟨d.erase,d.checked⟩

end TimeTravelZF.Aux
