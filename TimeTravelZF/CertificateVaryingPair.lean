import TimeTravelZF.CertificateVaryingEngine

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

def leftValue (o : Nat) (a : Num) := ArithTransfer.value (o+2) 1 a
def rightValue (o : Nat) (b : Num) := ArithTransfer.value (o+2) 0 b
def leftRep (a : Num) := represents (subTerm Signed.Term.var a) 1
def rightRep (b : Num) := represents (subTerm Signed.Term.var b) 0

def readOuter (o : Nat) (a b : Num) (C : F) (Γ : Ctx) :=
  leftValue o a :: rightValue o b :: C :: (Γ.map F.lift).map F.lift
def giveOuter (o : Nat) (a b : Num) (C : F) (Γ : Ctx) :=
  ((leftValue o a).conj ((rightValue o b).conj C)).neg ::
    rightRep b :: (((leftValue o a).conj ((rightValue o b).conj C)).ex.neg).lift ::
    leftRep a :: (Γ.map F.lift).map F.lift

def leftCtx (d : Bool) (o : Nat) (a b : Num) (C : F) (Γ : Ctx) :=
  if d then (leftValue o a).neg :: giveOuter o a b C Γ
  else (leftRep a).neg :: rightRep b :: readOuter o a b C Γ
def rightCtx (d : Bool) (o : Nat) (a b : Num) (C : F) (Γ : Ctx) :=
  if d then (rightValue o b).neg :: ((rightValue o b).conj C).neg :: giveOuter o a b C Γ
  else (rightRep b).neg :: readOuter o a b C Γ


structure PairContext (env : I → Fin n → Nat) (O : I → Nat) (T S : I → Num)
    (P : I → F) (G : I → Ctx) : Prop where
  offset : Values env O
  left : Numbers env T
  right : Numbers env S
  relation : Forms env P
  outer : Context env G

namespace PairContext
variable (h : PairContext env K T S P G)
include h
theorem beforeRead : Context env (fun j => readOuter (K j) (T j) (S j) (P j) (G j)) :=
  (h.left.valueAt h.offset.next.next (fun _ => by omega) 1 (by decide)).add
    ((h.right.valueAt h.offset.next.next (fun _ => by omega) 0 (by decide)).add
      (h.relation.add h.outer.object.object))

theorem beforeGive : Context env (fun j => giveOuter (K j) (T j) (S j) (P j) (G j)) := by
  have l := h.left.valueAt h.offset.next.next (fun _ => by omega) 1 (by decide)
  have r := h.right.valueAt h.offset.next.next (fun _ => by omega) 0 (by decide)
  have body := l.and (r.and h.relation)
  have rep := h.left.identity.representative (Values.const 0)
  have prev := (body.ex.neg.add (rep.add h.outer.object)).object
  have e : (fun j => List.map F.lift (((leftValue (K j) (T j)).conj
      ((rightValue (K j) (S j)).conj (P j))).ex.neg ::
      rightRep (T j) :: (G j).map F.lift)) =
      (fun j => (((leftValue (K j) (T j)).conj ((rightValue (K j) (S j)).conj (P j))).ex.neg).lift ::
        leftRep (T j) :: ((G j).map F.lift).map F.lift) := by
    funext j
    simp only [List.map_cons,leftRep,rightRep,liftRep]
  exact body.neg.add ((h.right.identity.representative (Values.const 0)).add (e ▸ prev))

theorem leftChild (d : Bool) :
    Context env (fun j => leftCtx d (K j) (T j) (S j) (P j) (G j)) := by
  cases d with
  | false =>
    exact (h.left.identity.representative (Values.const 1)).neg.add
      ((h.right.identity.representative (Values.const 0)).add h.beforeRead)
  | true =>
    exact (h.left.valueAt h.offset.next.next (fun _ => by omega) 1 (by decide)).neg.add
      h.beforeGive

theorem rightChild (d : Bool) :
    Context env (fun j => rightCtx d (K j) (T j) (S j) (P j) (G j)) := by
  cases d with
  | false =>
    exact (h.right.identity.representative (Values.const 0)).neg.add h.beforeRead
  | true =>
    have r := h.right.valueAt h.offset.next.next (fun _ => by omega) 0 (by decide)
    exact r.neg.add ((r.and h.relation).neg.add h.beforeGive)
end PairContext

end TermCode
end TimeTravelZF.Arithmetic.Certificate.Varying