import TimeTravelZF.CertificateVaryingVariable

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Varying
open Program Stopping Coding PRLogic
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction.Transfer
open ArithTransfer Rows
open Source.Quote (addr)
open Traversal (Rules)
open Aux.Union (tail)
variable {n m k : Nat} {Γ : Ctx} {A B : Signed.Formula} {f : Rules}
open Scan (cons)
open Scan.MP (fstNode sndNode)
open TreeScan.Travel.Inputs
open TupleCode (call first rest firstEval restEval predEval binaryEval)
open Pattern (eval consEval numeralEval)
open Traversal (choose select)
variable {d : Bool} {ρ : Fin n → Nat} {x y z : Term n} {s a b : Nat}
open AddressCode (ctxCode extend one oneEq quoted quotedValue cell cellEq label labelEq pairEq unpack unpackEq)
variable {C D : F} {u v : Tree} {w l r : Term n}

open Descend
open Der (openBoth)
open AddressCode (liftO liftN liftOEq liftNEq pack packValue witness witnessEq witnessN witnessNEq)
variable {Δ : Ctx} {t : Tree}
open F Relation
variable {i : Num}

open BinderCode
variable {I : Type} {env : I → Fin n → Nat} {G H : I → Ctx} {U V : I → Tree}

open Der

open Agreement
variable {P Q : I → F} {K : I → Nat}

variable {L M : I → Nat}

variable {T : I → Num}

set_option maxHeartbeats 35000
namespace TermCode
theorem nextIndex (d k : Nat) :
    ZF.up (RenameCode.index d k) = RenameCode.index (d+1) k := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    change RenameCode.index d k i + 1 = RenameCode.index (d+1) k (i+1)
    simp only [RenameCode.index,Nat.succ_lt_succ_iff]
    split <;> omega

theorem fixedGraph {d : Nat} {A : ZF.Formula} (k : Nat) (h : A.Scoped d) :
    A.rename (RenameCode.index d k) = A :=
  (ZF.Formula.rename_agree (τ := id) h (fun _ hi => ite_eq_left hi)).trans (ZF.Formula.rename_id _)

theorem shiftValue (t : Num) (d k p : Nat) (hp : p < d) :
    (ZF.Omega.value d p t).rename (RenameCode.index d k) =
      ZF.Omega.value (d+k) p t := by
  induction t generalizing d p with
  | var i =>
    simp only [ZF.Omega.value,ZF.Formula.rename,RenameCode.index,ite_eq_left hp,
      ite_eq_right (show ¬ i+d < d by omega),Nat.add_assoc]
  | zero => exact fixedGraph k (ZF.Omega.scoped_zero hp)
  | succ t ih =>
    simp only [ZF.Omega.value,ZF.Formula.rename,nextIndex]
    rw [ih _ 0 (by omega),fixedGraph k (ZF.Omega.scoped_successor (by omega) (by omega))]
    rw [show d+1+k=d+k+1 by omega]
  | add a b l r =>
    simp only [ZF.Omega.value,ZF.Formula.rename,nextIndex]
    rw [l _ 1 (by omega),r _ 0 (by omega),
      fixedGraph k (ZF.Omega.scoped_add (by omega) (by omega) (by omega))]
    rw [show d+1+1+k=d+k+2 by omega]
  | mul a b l r =>
    simp only [ZF.Omega.value,ZF.Formula.rename,nextIndex]
    rw [l _ 1 (by omega),r _ 0 (by omega),
      fixedGraph k (ZF.Omega.scoped_mul (by omega) (by omega) (by omega))]
    rw [show d+1+1+k=d+k+2 by omega]


end TermCode

theorem Values.leftOfPair (v : Values env (fun j => pair (K j) (L j))) :
    Values env K := by
  obtain ⟨x,e⟩ := v
  refine ⟨.unary .leftCode x,fun j => ?_⟩
  rw [GroupCode.unaryEval,TupleCode.call,eval_leftCode,e,unpair_pair]
theorem Values.rightOfPair (v : Values env (fun j => pair (K j) (L j))) :
    Values env L := by
  obtain ⟨x,e⟩ := v
  refine ⟨.unary .rightCode x,fun j => ?_⟩
  rw [GroupCode.unaryEval,TupleCode.call,eval_rightCode,e,unpair_pair]

theorem Numbers.bothGraphs (t : Numbers env T) :
    Values env (fun j => pair (ZF.Omega.value 2 0 (T j)).code
      (ZF.Omega.value 2 1 (T j)).code) := by
  obtain ⟨x,e⟩ := t
  refine ⟨.unary valuePair x,fun j => ?_⟩
  rw [GroupCode.unaryEval,TupleCode.call,e]
  exact eval_valuePair _

theorem Values.interpret {A : I → ZF.Formula} (h : Values env (fun j => (A j).code)) :
    Forms env (fun j => embed (ZF.Bisimulation.templates.translate (A j))) := by
  obtain ⟨x,e⟩ := h
  refine ⟨.unary (Source.render ZF.Bisimulation.templates) x,fun j => ?_⟩
  rw [GroupCode.unaryEval,TupleCode.call,e]
  exact Source.eval_render _ _

theorem Numbers.base (t : Numbers env T) (p : Nat) (hp : p ≤ 1) :
    Forms env (fun j => value 2 p (T j)) := by
  rcases show p = 0 ∨ p = 1 by omega with rfl | rfl
  · exact Values.interpret (A := fun j => ZF.Omega.value 2 0 (T j)) t.bothGraphs.leftOfPair
  · exact Values.interpret (A := fun j => ZF.Omega.value 2 1 (T j)) t.bothGraphs.rightOfPair

theorem Numbers.valueAt (t : Numbers env T) (o : Values env K) (lo : ∀ j, 2 ≤ K j)
    (p : Nat) (hp : p ≤ 1) : Forms env (fun j => value (K j) p (T j)) := by
  obtain ⟨x,e⟩ := t.base p hp
  obtain ⟨y,h⟩ := o
  refine ⟨renameAt x (.numeral 2) (.binary .sub y (.numeral 2)),fun j => ?_⟩
  have sub : eval (env j) (.binary .sub y (.numeral 2)) = K j-2 := by
    rw [binaryEval,h,numeralEval,eval_sub]
  rw [renameEq (e j) (numeralEval _ _) sub]
  unfold ArithTransfer.value
  rw [embed_rename,← ZF.Bisimulation.templates.rename,TermCode.shiftValue _ _ _ _ (by omega),
    Nat.add_sub_of_le (lo j)]

end TimeTravelZF.Arithmetic.Certificate.Varying