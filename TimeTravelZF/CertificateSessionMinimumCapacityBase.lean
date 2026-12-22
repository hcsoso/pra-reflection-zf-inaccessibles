import TimeTravelZF.CertificateParameterLimit
import TimeTravelZF.TripAgreementProofTreeNumericBuild
import TimeTravelZF.CheckCompile

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Slot.MinimumSize
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open Travel Travel.Agreement Travel.Agreement.ProofTree
open Source.Quote Library.Encode
open Travel.Inputs
variable {n m : Nat}
set_option maxHeartbeats 5000000
set_option maxRecDepth 7000
set_option pp.maxSteps 150

theorem literal (i : Nat) : peak (lit i) ≤ 12 := by
  unfold lit
  induction i with
  | zero => decide
  | succ i ih => change max 1 (max 0 (max (peak (constNat 2 i)) 0)) ≤ 12; omega

theorem tagged (i : Nat) {p : Program 2} (h : peak p ≤ 12) :
    peak (Lowering.fixed i p) ≤ 12 := by
  change max 2 (max (peak nodeCode) (max (peak (lit i)) (max (peak p) 0))) ≤ 12
  have l := literal i
  have small : peak nodeCode ≤ 12 := by decide
  omega

theorem paired {p q : Program 2} (hp : peak p ≤ 12) (hq : peak q ≤ 12) :
    peak (Source.Quote.mk p q) ≤ 12 := by
  change max 2 (max (peak pairCode) (max (peak p) (max (peak q) 0))) ≤ 12
  have small : peak pairCode ≤ 12 := by decide
  omega

theorem quotedNum (x : Aux.Num) : peak (num x) ≤ 12 := by
  induction x <;> rw [num] <;> apply tagged <;> first | apply literal | assumption | exact paired (by assumption) (by assumption)

theorem quoted (A : Aux.F) : peak (Source.Quote.form A) ≤ 12 := by
  induction A <;> rw [Source.Quote.form] <;> apply tagged <;>
    first | apply literal | assumption | apply paired <;> first | apply literal | apply quotedNum | assumption

def cost (x : Term n) := max 12 (peak (Test.term x))

theorem unary (f : Program 1) (x : Term n) : cost (.unary f x) = max (peak f) (cost x) := by
  change max 12 (max 1 (max (peak f) (max (peak (Test.term x)) 0))) = _
  unfold cost
  omega

theorem binary (f : Program 2) (x y : Term n) : cost (.binary f x y) = max (peak f) (max (cost x) (cost y)) := by
  change max 12 (max 2 (max (peak f) (max (peak (Test.term x)) (max (peak (Test.term y)) 0)))) = _
  unfold cost
  omega


open Inputs.Archive.Links
theorem floorCost (x : Term n) : 12 ≤ cost x := Nat.le_max_left _ _

theorem unarySmall (f : Program 1) (h : peak f ≤ 12) (x : Term n) :
    cost (.unary f x) = cost x :=
  (unary _ _).trans (Nat.max_eq_right (Nat.le_trans h (floorCost x)))

theorem binarySmall (f : Program 2) (h : peak f ≤ 12) (x y : Term n) :
    cost (.binary f x y) = max (cost x) (cost y) :=
  (binary _ _ _).trans (Nat.max_eq_right (Nat.le_trans h (Nat.le_trans (floorCost x) (Nat.le_max_left _ _))))

theorem zeroCost : cost (.zero : Term n) = 12 := by rfl

theorem formCost (A : Aux.F) : cost (val (n := n) (Source.Quote.form A)) = 12 := by
  rw [val,binarySmall _ (quoted A),zeroCost,Nat.max_self]

theorem pointerCost (c : Term n) : cost (Cert.pointer c) = cost c := by
  simp only [Cert.pointer,Cert.details,snd,hd,unarySmall .leftCode (by decide),
    unarySmall .rightCode (by decide),unarySmall .pred (by decide)]

theorem headCost (A : Aux.F) (v x c : Term n) :
    cost (Cert.header (val (Source.Quote.form A)) x v (Cert.pointer c)) =
      max (cost x) (max (cost v) (cost c)) := by
  simp only [Cert.header, Travel.pair, binarySmall .pairCode (by decide), formCost, pointerCost]
  have := floorCost x
  omega

theorem childCost (h l r : Term n) :
    cost (TreeScan.node h l r) = max (cost h) (max (cost l) (cost r)) := by
  simp only [TreeScan.node, binarySmall .nodeCode (by decide), binarySmall .pairCode (by decide)]

theorem lhsCost (x : Term n) : cost (lhs x) = cost x := by
  simp only [lhs,tl,unarySmall .leftCode (by decide),unarySmall .rightCode (by decide),unarySmall .pred (by decide)]

theorem rhsCost (x : Term n) : cost (rhs x) = cost x := by
  simp only [rhs,tl,unarySmall .rightCode (by decide),unarySmall .pred (by decide)]

theorem envCost (b : Bool) (v x : Term n) : cost (Env.extended b v x) = max (cost v) (cost x) := by
  exact binarySmall _ (by cases b <;> decide) _ _

theorem rebuildCost (A : Aux.F) (v x c : Term n) :
    cost (NumericLift.rebuild A v x c) = max (cost x) (max (cost v) (cost c)) := by
  induction A generalizing v x c
  all_goals
    have hx := floorCost x
    simp only [NumericLift.rebuild, childCost, headCost, zeroCost, *, lhsCost, rhsCost, envCost]
    omega


theorem maxBound {r : Nat} (f : Fin m → Nat) (h : ∀ i, f i ≤ r) : maximum f ≤ r := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih => exact Nat.max_le.mpr ⟨h 0,ih _ (fun i => h i.succ)⟩

theorem packBound (f : Fin m → Program n) (i : Fin m) : peak (f i) ≤ peaks (Test.pack f) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    cases i using Fin.cases with
    | zero => exact Nat.le_max_left _ _
    | succ i => exact Nat.le_trans (ih (fun j => f j.succ) i) (Nat.le_max_right _ _)

theorem compileBound (t : Term n) : termPeak t ≤ peak (Test.term t) := by
  induction t with
  | var i => exact Nat.zero_le _
  | app f xs ih =>
    rw [termPeak,Test.term,peak]
    exact Nat.le_trans (Nat.max_le.mpr ⟨Nat.le_max_left _ _,maxBound _
      (fun i => Nat.le_trans (ih i) (Nat.le_trans (packBound (fun j => Test.term (xs j)) i)
        (Nat.le_max_right _ _)))⟩) (Nat.le_max_right _ _)

theorem costBound (t : Term n) : termPeak t ≤ cost t :=
  Nat.le_trans (compileBound t) (Nat.le_max_right _ _)

theorem renameBound (t : Term m) (ρ : Fin m → Fin n) :
    termPeak (t.rename ρ) ≤ termPeak t := by
  induction t with
  | var => exact Nat.zero_le _
  | app f xs ih =>
    rw [Term.rename,termPeak,termPeak]
    exact Nat.max_le.mpr ⟨Nat.le_max_left _ _,maxBound _
      (fun i => Nat.le_trans (ih i) (Nat.le_trans (below (fun j => termPeak (xs j)) i)
        (Nat.le_max_right _ _)))⟩

theorem substBound {d : Nat} (t : Term m) (σ : Fin m → Term n)
    (h : termPeak t ≤ d) (e : ∀ i, termPeak (σ i) ≤ d) :
    termPeak (t.subst σ) ≤ d := by
  induction t with
  | var i => exact e i
  | app f xs ih =>
    rw [termPeak] at h
    rw [Term.subst,termPeak]
    exact Nat.max_le.mpr ⟨(Nat.max_le.mp h).1,maxBound _ (fun i =>
      ih i (Nat.le_trans (below (fun j => termPeak (xs j)) i) (Nat.max_le.mp h).2))⟩

theorem formulaBound {d : Nat} (p : Formula m) (σ : Fin m → Term n)
    (h : formulaPeak p ≤ d) (e : ∀ i, termPeak (σ i) ≤ d) :
    formulaPeak (p.subst σ) ≤ d := by
  induction p generalizing n with
  | falsum => exact Nat.zero_le _
  | eq t u =>
    rw [formulaPeak] at h
    exact Nat.max_le.mpr ⟨substBound t σ (Nat.max_le.mp h).1 e,substBound u σ (Nat.max_le.mp h).2 e⟩
  | imp a b ia ib | conj a b ia ib =>
    rw [formulaPeak] at h
    exact Nat.max_le.mpr ⟨ia σ (Nat.max_le.mp h).1 e,ib σ (Nat.max_le.mp h).2 e⟩
  | all a ih | ex a ih =>
    apply ih (Fin.cases (.var 0) (fun i => (σ i).rename Fin.succ)) h
    intro i
    cases i using Fin.cases with
    | zero => exact Nat.zero_le _
    | succ i => exact Nat.le_trans (renameBound (σ i) Fin.succ) (e i)


theorem ternary (f : Program 3) (x y z : Term n) :
    cost (.ternary f x y z) = max (peak f) (max (cost x) (max (cost y) (cost z))) := by
  change max 12 (max 3 (max (peak f) (max (peak (Test.term x)) (max (peak (Test.term y))
    (max (peak (Test.term z)) 0))))) = _
  unfold cost
  omega

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot.MinimumSize
