import TimeTravelZF.CertificateShift

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Shift
open Program Stopping Coding Indexed Scan.MP PRLogic
open Aux.Replay.Numeric.Internal (gate)

def first := lhs raw
def second := rhs raw
def atom := nodeCode.apply₂ (constNat 2 1)
  (nodeCode.apply₂ (expr.apply₂ first W) (expr.apply₂ second W))
def binary := nodeCode.apply₂ (lhs X) (nodeCode.apply₂ (fetch first W) (fetch second W))
def quant := nodeCode.apply₂ (lhs X) (fetch raw (succ.apply₁ W))
def formStep := ifZero.apply₃ (lhs X) X
  (ifLt (lhs X) (constNat 2 2) atom (ifLt (lhs X) (constNat 2 4) binary quant))
def form := scan formStep
def F (x d : Nat) := atKey formStep x d

theorem tagValue (i p d : Nat) : (lhs X).eval (env formStep (node i p) d) = i := by
  rw [lhsValue,source,fstNode]
theorem rawValue (s : Program 2) (i p d : Nat) : raw.eval (env s (node i p) d) = p := by
  rw [raw,rhsValue,source,sndNode]

theorem splitValue (i p d : Nat) :
    F (node i p) d = if i = 0 then node i p else if i < 2 then
      atom.eval (env formStep (node i p) d) else if i < 4 then
      binary.eval (env formStep (node i p) d) else quant.eval (env formStep (node i p) d) := by
  rw [F,evalScan]
  change (ifZero.apply₃ (lhs X) X (ifLt _ _ _ (ifLt _ _ _ _))).eval (env formStep _ _) = _
  rw [app₃,eval_ifZero,eval_ifLt,eval_ifLt,tagValue,source,eval_constNat,eval_constNat]

theorem equalValue (x y d : Nat) :
    F (node 1 (node x y)) d = node 1 (node (T x d) (T y d)) := by
  rw [splitValue]
  change atom.eval (env formStep (node 1 (node x y)) d) = _
  simp only [atom,first,second,app₂,eval_nodeCode,eval_constNat,lhsValue,rhsValue,
    rawValue,width,fstNode,sndNode]
  rfl

theorem binaryValue (i x y d : Nat) :
    binary.eval (env formStep (node i (node x y)) d) =
      node i (node (F x d) (F y d)) := by
  let ρ := env formStep (node i (node x y)) d
  have l : first.eval ρ = x := by rw [first,lhsValue,rawValue,fstNode]
  have r : second.eval ρ = y := by rw [second,rhsValue,rawValue,sndNode]
  have a : (fetch first W).eval ρ = F x d :=
    lookup l (width _ _ _) (fixed _ (Nat.lt_trans (left_lt_node _ _) (right_lt_node _ _)))
  have b : (fetch second W).eval ρ = F y d :=
    lookup r (width _ _ _) (fixed _ (Nat.lt_trans (right_lt_node _ _) (right_lt_node _ _)))
  rw [binary,app₂,app₂,eval_nodeCode,eval_nodeCode,tagValue,a,b]

theorem quantValue (i x d : Nat) :
    quant.eval (env formStep (node i x) d) = node i (F x (d+1)) := by
  rw [quant,app₂,eval_nodeCode,tagValue]
  exact congrArg (node i) (lookup (rawValue _ _ _ _) ((Symbol.succEval _ _).trans
    (congrArg Nat.succ (width _ _ _))) (deeper _ (right_lt_node _ _)))

theorem mapFormula {n : Nat} (A : Formula n) (d : Nat) :
    F (formula A) d = formula (A.rename (insert n d)) := by
  induction A generalizing d with
  | falsum => rw [formula,splitValue]; rfl
  | eq x y => rw [formula,equalValue,mapTerm,mapTerm]; rfl
  | imp A B u v | conj A B u v =>
    rw [formula,splitValue,binaryValue,u,v]; rfl
  | all A ih | ex A ih =>
    rw [formula,splitValue,quantValue,ih,Formula.rename,under]; rfl

def contextStep := ifZero.apply₃ (.proj 0) (.zero 2)
  (nodeCode.apply₂ (form.apply₂ (lhs (.proj 0)) (.zero 2))
    (readTable.apply₃ (.proj 0) (.proj 1) (rhs (.proj 0))))
def liftContext := course contextStep

theorem liftNil : liftContext.eval (Fin.cases 0 Fin.elim0) = 0 := by
  rw [liftContext,eval_course]
  change (ifZero.apply₃ (.proj 0) (.zero 2) _).eval (two 0 _) = _
  rw [app₃,eval_ifZero,project,first₂]
  simp only [↓reduceIte]
  rfl

theorem liftCons (x g : Nat) :
    liftContext.eval (Fin.cases (node x g) Fin.elim0) =
      node (F x 0) (liftContext.eval (Fin.cases g Fin.elim0)) := by
  rw [liftContext,eval_course]
  change (ifZero.apply₃ (.proj 0) (.zero 2) (nodeCode.apply₂ (form.apply₂ _ _)
    (readTable.apply₃ _ _ _))).eval (two (node x g) _) = _
  rw [app₃,eval_ifZero,app₂,eval_nodeCode,app₂,app₃,lhsValue,rhsValue,project,project,
    first₂,last₂,fstNode,sndNode,eval_readTable _ (right_lt_node _ _)]
  simp only [show node x g ≠ 0 from node_ne_nil _ _,↓reduceIte]
  rfl

theorem mapContext {n : Nat} (Γ : List (Formula n)) :
    liftContext.eval (Fin.cases (context Γ) Fin.elim0) = context (Γ.map Formula.weaken) := by
  induction Γ with
  | nil => exact liftNil
  | cons A Γ ih => rw [context,liftCons,mapFormula,zeroInsert,ih]; rfl

def scope : Program 3 := ifZero.apply₃ (.proj 1) (.zero 3)
  (gate (Context.valid.apply₂ (.proj 1) (.proj 0)) (constNat 3 1)
    (gate (.proj 2) (liftContext.apply₁ (.proj 1)) (constNat 3 1)))

theorem scopeIff (n g h : Nat) : scope.eval (three n g h) = 1 ↔
    ∃ (A : Formula n) (Γ : List (Formula n)), g = context (A :: Γ) ∧
      h = context ((A :: Γ).map Formula.weaken) := by
  rw [scope,app₃,eval_ifZero,Scan.gateValue,Scan.gateValue,app₂,app₁,
    project,project,project,first₃,second₃,last₃,eval_constNat]
  constructor
  · intro e
    split at e
    next => exact False.elim (Nat.zero_ne_one e)
    next nz =>
      split at e
      next valid =>
        obtain ⟨Γ,rfl⟩ := Context.invert g n valid
        cases Γ with
        | nil => exact False.elim (nz rfl)
        | cons A Γ =>
          rw [mapContext] at e
          split at e
          next u => exact ⟨A,Γ,rfl,u⟩
          next => contradiction
      next => contradiction
  · rintro ⟨A,Γ,rfl,rfl⟩
    have pos : context (A :: Γ) ≠ 0 := node_ne_nil _ _
    have e := Context.forward (A :: Γ)
    unfold Context.V at e
    rw [e,mapContext]
    simp only [pos,↓reduceIte]

end TimeTravelZF.Arithmetic.Certificate.Shift