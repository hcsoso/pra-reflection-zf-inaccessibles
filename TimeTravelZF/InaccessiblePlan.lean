import TimeTravelZF.InaccessibleRegion
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible
open Coding Arithmetic Arithmetic.Program Arithmetic.Stopping
namespace Machine
variable {m : Nat}

abbrev Plan := Nat × Bool × Dots.Edges

def planCode (p : Plan) := pair p.1 (pair (boolCode p.2.1) (Diagram.edges p.2.2))

def proposal (roof : Bool) (level arrows : Program 2) :=
  Program.succ.apply₁ (pairCode.apply₂ level
    (pairCode.apply₂ (constNat 2 (boolCode roof)) arrows))

theorem proposalOK (r : Bool) (l a : Program 2) (b x i : Nat) (es : Dots.Edges)
    (hl : l.eval (two b x) = i) (ha : a.eval (two b x) = Diagram.edges es) :
    (proposal r l a).eval (two b x) = planCode (i,r,es)+1 := by
  rw [proposal,app₁,successor,app₂,app₂,hl,ha,eval_constNat,eval_pairCode,eval_pairCode]
  rfl

def roofPlan (n : Nat) : Program 2 :=
  ifLt (constNat 2 n) (.proj 1) (constNat 2 0) (proposal true (.proj 1) (upperEdges n))

def basePlan (n : Nat) : Program 2 :=
  ifLt (.proj 1) ((width n).apply₁ (.proj 0))
    (proposal false (level n) (insertEdges n)) (constNat 2 0)

theorem roofPlanOK (n : Nat) (b : Board) (i : Nat) :
    (roofPlan n).eval (two b.code i) =
      optionNatCode ((b.plan n (.roof i)).map planCode) := by
  rw [roofPlan,eval_ifLt,eval_constNat,project,last₂,eval_constNat,
    proposalOK true (.proj 1) _ b.code i i _ rfl (upperOK n b i)]
  split
  next h => simp [Board.plan,guard,Nat.not_le_of_gt h] <;> rfl
  next h => simp [Board.plan,guard,Nat.le_of_not_gt h] <;> rfl

theorem basePlanOK (n : Nat) (b : Board) (x : Nat) :
    (basePlan n).eval (two b.code x) =
      optionNatCode ((b.plan n (.insert x)).map planCode) := by
  rw [basePlan,eval_ifLt,app₁,project,project,first₂,last₂,widthOK,eval_constNat,
    proposalOK _ _ _ _ _ _ _ (levelOK n b x) (insertOK n b x)]
  split <;> rename_i h <;> simp [Board.plan,guard,h] <;> rfl

def decodeBirth : Nat → Option Birth
  | 0 => none
  | p+1 =>
    let (tag,x) := unpair p
    if tag = 0 then some (.roof x) else if tag = 1 then some (.insert x) else none

theorem birth_iff {a : Birth} {i : Nat} : decodeBirth i = some a ↔ a.code = i := by
  constructor
  · cases i with
    | zero => simp [decodeBirth]
    | succ p =>
      obtain ⟨k,x,rfl⟩ : ∃ k x, p = pair k x := ⟨_,_,(pair_unpair p).symm⟩
      simp only [decodeBirth,unpair_pair]
      split
      next h => subst k; intro e; cases e; rfl
      next =>
        split
        next h => subst k; intro e; cases e; rfl
        next => simp
  · rintro rfl
    cases a <;> simp [Birth.code,node,decodeBirth]

def dispatch (r a : Program 2) : Program 2 :=
  let x : Program 2 := .proj 1
  let p := pred.apply₁ x
  let tag := leftCode.apply₁ p
  let data := rightCode.apply₁ p
  let fail := constNat 2 0
  ifZero.apply₃ x fail (ifZero.apply₃ tag (r.apply₂ (.proj 0) data)
    (ifOne tag (a.apply₂ (.proj 0) data) fail))

theorem dispatchOK (r a : Program 2) (b p : Nat) :
    (dispatch r a).eval (two b (p+1)) =
      if (unpair p).1 = 0 then r.eval (two b (unpair p).2)
      else if (unpair p).1 = 1 then a.eval (two b (unpair p).2) else 0 := by
  simp only [dispatch,app₃,app₂,app₁,project,first₂,last₂,eval_ifZero,eval_ifOne,
    eval_constNat,eval_pred,Nat.add_sub_cancel,eval_leftCode,eval_rightCode,Nat.succ_ne_zero,↓reduceIte]

def plan (n : Nat) := dispatch (roofPlan n) (basePlan n)

theorem planOK (n : Nat) (b : Board) (i : Nat) :
    (plan n).eval (two b.code i) =
      optionNatCode (((decodeBirth i).bind (b.plan n)).map planCode) := by
  cases i with
  | zero => rfl
  | succ p =>
    rw [plan,dispatchOK,roofPlanOK,basePlanOK,decodeBirth]
    cases unpair p with
    | mk tag x =>
      by_cases a : tag = 0 <;> by_cases c : tag = 1 <;> simp [a,c,optionNatCode] <;> rfl

end Machine
end TimeTravelZF.Inaccessible
