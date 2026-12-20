import TimeTravelZF.CertificateVaryingZero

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

variable {L : I → Nat} {T S : I → Num}

theorem Values.const (k : Nat) : Values env (fun _ => k) :=
  ⟨.numeral k,fun _ => numeralEval _ _⟩

theorem Values.paired (h : Values env K) (l : Values env L) :
    Values env (fun j => pair (K j) (L j)) := by
  obtain ⟨x,e⟩ := h
  obtain ⟨y,f⟩ := l
  refine ⟨.binary .pairCode x y,fun j => ?_⟩
  rw [binaryEval,e,f,eval_pairCode]

theorem Values.plus (h : Values env K) (l : Values env L) :
    Values env (fun j => K j + L j) := by
  obtain ⟨x,e⟩ := h
  obtain ⟨y,f⟩ := l
  refine ⟨.binary .add x y,fun j => ?_⟩
  rw [binaryEval,e,f,eval_add]

theorem Values.tag (h : Values env K) (a : Nat) :
    Values env (fun j => node a (K j)) := by
  obtain ⟨x,e⟩ := h
  refine ⟨cons (.numeral a) x,fun j => ?_⟩
  rw [consEval,numeralEval,e]

theorem Values.atoms (A : ZF.Formula) (σ : I → Nat → Nat)
    (h : ∀ k, Values env (fun j => σ j k)) :
    Forms env (fun j => embed (A.rename (σ j))) := by
  induction A generalizing σ with
  | eq a b => exact ((h a).paired (h b)).tag 0
  | mem a b => exact ((h a).paired (h b)).tag 1
  | neg A ih => exact (ih σ h).neg
  | conj A B l r => exact (l σ h).and (r σ h)
  | ex A ih =>
    refine Forms.ex (ih (fun j => ZF.up (σ j)) ?_)
    intro k
    cases k with
    | zero => exact Values.const 0
    | succ k => exact (h k).next

theorem Values.same (h : Values env K) (l : Values env L) :
    Forms env (fun j => sameAt (K j) (L j)) := by
  refine Values.atoms ZF.Bisimulation.same (fun j => ZF.push (K j) (ZF.push (L j) id)) ?_
  rintro (_|_|k)
  · exact h
  · exact l
  · exact Values.const k

def Numbers (env : I → Fin n → Nat) (T : I → Num) :=
  Values env (fun j => (T j).code)

theorem Values.variable (h : Values env K) :
    Numbers env (fun j => .var (K j)) := h.tag 0

namespace Numbers
theorem const (i : Num) : Numbers env (fun _ => i) := Values.const i.code
theorem succ (u : Numbers env T) : Numbers env (fun j => .succ (T j)) := Values.tag u 2
theorem add (u : Numbers env T) (v : Numbers env S) :
    Numbers env (fun j => .add (T j) (S j)) := (Values.paired u v).tag 3
theorem mul (u : Numbers env T) (v : Numbers env S) :
    Numbers env (fun j => .mul (T j) (S j)) := (Values.paired u v).tag 4
theorem row (u : Numbers env T) (h : Values env K) :
    Forms env (fun j => F.row (T j) (K j)) := (Values.paired u h).tag 5
theorem equal (u : Numbers env T) (v : Numbers env S) :
    Forms env (fun j => F.numEq (T j) (S j)) := (Values.paired u v).tag 6
theorem less (u : Numbers env T) (v : Numbers env S) :
    Forms env (fun j => F.lt (T j) (S j)) := (Values.paired u v).tag 7
theorem representative (u : Numbers env T) (h : Values env K) :
    Forms env (fun j => represents (T j) (K j)) :=
  ((u.row (Values.const 0)).and (h.next.same (Values.const 0))).ex
theorem identity (u : Numbers env T) :
    Numbers env (fun j => subTerm Signed.Term.var (T j)) := by
  simp only [AuxCode.unchanged]
  exact u
end Numbers

namespace TermCode
structure Arguments where
  dir : Bool
  offset : Nat
  pos : Nat
  index : Nat
  Γ : Ctx
  l : Nat
  r : Nat

namespace Arguments
def data (j : Arguments) := input j.dir j.offset j.pos (.var j.index) j.Γ
def vars (j : Arguments) := three j.data j.l j.r
theorem context : Context vars Arguments.Γ :=
  ⟨contextAt (.var 0),fun _ => contextEq (tEq _ _ _)⟩
theorem positionValue : Values vars Arguments.pos :=
  ⟨position (.var 0),fun _ => positionEq (tEq _ _ _)⟩
theorem offsetValue : Values vars Arguments.offset :=
  ⟨offsetAt (.var 0),fun _ => offsetEq (tEq _ _ _)⟩
theorem indexValue : Values vars Arguments.index := by
  refine ⟨rest (number (.var 0)),fun j => ?_⟩
  have e : eval (vars j) (.var 0) = input j.dir j.offset j.pos (.var j.index) j.Γ := tEq _ _ _
  rw [restEval,numberEq e,Signed.Term.code,sndNode]
theorem inputRep : Forms vars (fun j => represents (.var j.index) (j.index+j.offset)) :=
  indexValue.variable.representative (indexValue.plus offsetValue)
theorem outputRep : Forms vars (fun j => represents (.var j.index) j.pos) :=
  indexValue.variable.representative positionValue
theorem comparison : Forms vars (fun j => sameAt j.pos (j.index+j.offset)) :=
  positionValue.same (indexValue.plus offsetValue)
end Arguments
end TermCode

end TimeTravelZF.Arithmetic.Certificate.Varying