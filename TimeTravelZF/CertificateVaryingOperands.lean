import TimeTravelZF.CertificateVaryingPair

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

namespace TermCode
variable {p o : Nat} {q : Num}

open Aux.Trace
variable {op : Op} {i₁ i₂ : Num} {T S : I → Num}

structure Operands where
  o : Nat
  a : Num
  b : Num
  Γ : Ctx

namespace Operands
variable (d : Bool) (p : Nat) (op : Op)
def vars (j : Operands) := single (input d j.o p (op.result j.a j.b) j.Γ)
theorem pairValue : Values (vars d p op) (fun j => pair j.a.code j.b.code) := by
  refine ⟨rest (number (.var 0)),fun j => ?_⟩
  have h : eval (vars d p op j) (.var 0) = input d j.o p (op.result j.a j.b) j.Γ := sEq _
  rw [restEval,numberEq h]
  cases op <;> rw [Op.result,Signed.Term.code,sndNode]

theorem pairContext : PairContext (vars d p op) Operands.o Operands.a Operands.b
    (fun _ => op.rel.test 1 0 (p+2)) Operands.Γ :=
  ⟨⟨offsetAt (.var 0),fun _ => offsetEq (sEq _)⟩,(pairValue d p op).leftOfPair,
    (pairValue d p op).rightOfPair,Forms.const _,⟨contextAt (.var 0),fun _ => contextEq (sEq _)⟩⟩
end Operands

def subInput (l : Bool) (d : Bool) (p o : Nat) (op : Op) (a b : Num) (Γ : Ctx) :=
  let C := op.rel.test 1 0 (p+2)
  if l then input d (o+2) 1 a (leftCtx d o a b C Γ)
  else input d (o+2) 0 b (rightCtx d o a b C Γ)

def Subterm (r : Term 1) (l : Bool) (d : Bool) (p : Nat) (op : Op) :=
  ∀ (o : Nat) (a b : Num) (Γ : Ctx),
    eval (single (input d o p (op.result a b) Γ)) r = subInput l d p o op a b Γ

theorem subtermAt (l d : Bool) (p : Nat) (op : Op) : ∃ r, Subterm r l d p op := by
  have h := Operands.pairContext d p op
  obtain ⟨x,e⟩ := h.offset.next.next
  cases l with
  | true =>
    obtain ⟨y,u⟩ := h.left
    obtain ⟨z,g⟩ := h.leftChild d
    refine ⟨cons y (cons (.numeral d.toNat) (cons (.numeral 1) (cons x z))),?_⟩
    intro o a b Γ
    change eval (Operands.vars d p op ⟨o,a,b,Γ⟩) _ = _
    rw [consEval,consEval,consEval,consEval,numeralEval,numeralEval,u,e,g]
    rfl
  | false =>
    obtain ⟨y,u⟩ := h.right
    obtain ⟨z,g⟩ := h.rightChild d
    refine ⟨cons y (cons (.numeral d.toNat) (cons (.numeral 0) (cons x z))),?_⟩
    intro o a b Γ
    change eval (Operands.vars d p op ⟨o,a,b,Γ⟩) _ = _
    rw [consEval,consEval,consEval,consEval,numeralEval,numeralEval,u,e,g]
    rfl

theorem subtermPos (l : Bool) (p : Nat) (op : Op) : ∃ r, ∀ d, Subterm r l d p op := by
  obtain ⟨x,u⟩ := subtermAt l false p op
  obtain ⟨y,v⟩ := subtermAt l true p op
  refine ⟨choose (flag (.var 0)) x y,?_⟩
  intro d o a b Γ
  rw [Traversal.select,flagValue (sEq _)]
  cases d
  · exact u o a b Γ
  · exact v o a b Γ

theorem subtermOp (l : Bool) (op : Op) : ∃ r, ∀ p, p ≤ 1 → ∀ d, Subterm r l d p op := by
  obtain ⟨x,u⟩ := subtermPos l 0 op
  obtain ⟨y,v⟩ := subtermPos l 1 op
  refine ⟨choose (position (.var 0)) x y,?_⟩
  intro p hp d o a b Γ
  rw [Traversal.select,positionEq (sEq _)]
  rcases show p = 0 ∨ p = 1 by omega with rfl | rfl
  · exact u d o a b Γ
  · exact v d o a b Γ

def operation (x : Term n) := Term.unary .pred (.unary .pred (.unary .pred (first (number x))))
theorem operationEq (h : eval ρ x = input d o p (op.result i₁ i₂) Γ) :
    eval ρ (operation x) = match op with | .plus => 0 | .times => 1 := by
  rw [operation,predEval,predEval,predEval,firstEval,numberEq h]
  cases op <;> simp only [Op.result,Signed.Term.code,fstNode,Nat.reduceSub] <;> rfl

theorem subterm (l : Bool) : ∃ r, ∀ op p, p ≤ 1 → ∀ d, Subterm r l d p op := by
  obtain ⟨x,u⟩ := subtermOp l .plus
  obtain ⟨y,v⟩ := subtermOp l .times
  refine ⟨choose (operation (.var 0)) x y,?_⟩
  intro op p hp d o a b Γ
  rw [Traversal.select,operationEq (sEq _)]
  cases op
  · exact u p hp d o a b Γ
  · exact v p hp d o a b Γ

end TermCode
end TimeTravelZF.Arithmetic.Certificate.Varying