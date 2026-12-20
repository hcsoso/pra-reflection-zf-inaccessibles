import TimeTravelZF.CertificateVaryingJoin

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
variable {T S : I → Num}

theorem Numbers.fixedNumber (env : I → Fin n → Nat) (i : Num) :
    Numbers env (fun _ => i) := Numbers.const i

theorem Numbers.quoted (t : Numbers env T) :
    Values env (fun j => program (Source.Quote.num (T j))) := by
  obtain ⟨x,e⟩ := t
  refine ⟨.binary SourceProgram.termP x (.numeral 0),fun j => ?_⟩
  rw [binaryEval,e,numeralEval]
  exact AddressCode.termValue _

namespace Forms
theorem atNumber (p : Forms env P) (i : Numbers env T)
    (q : Forms env (fun j => (P j).instN (T j))) (u : UniformTree env U) :
    UniformTree env (fun j => .instanceN (P j) (T j) (U j)) := by
  intro G g
  obtain ⟨l,a⟩ := u (q.neg.add g)
  obtain ⟨x,e⟩ := p
  obtain ⟨v,k⟩ := i.quoted
  obtain ⟨z,c⟩ := g
  exact ⟨one 9 (AddressCode.pair (quoted x) v) z l,
    fun j => oneEq 9 (pairEq (quotedValue (e j)) (k j)) (c j) (a j)⟩

theorem leastAt (p : Forms env P) (i : Numbers env T) (q : Forms env (fun j => (P j).instN (T j)))
    (r : Forms env (fun j => leastNumber (P j))) :
    UniformTree env (fun j => .least (P j) (T j)) := by
  intro G g
  obtain ⟨x,e⟩ := p
  obtain ⟨v,k⟩ := i.quoted
  obtain ⟨y,d⟩ := q
  obtain ⟨w,f⟩ := r.neg
  obtain ⟨z,c⟩ := g
  let data := AddressCode.pair
    (AddressCode.pair (quoted x) v)
    (AddressCode.pair (quoted y) (quoted w))
  exact ⟨cell 0 (label 26 data) z AddressCode.nil AddressCode.nil,fun j =>
    cellEq 0 (labelEq 26 (pairEq (pairEq (quotedValue (e j)) (k j))
      (pairEq (quotedValue (d j)) (quotedValue (f j))))) (c j) (numeralEval _ _) (numeralEval _ _)⟩

theorem calculate (a : Numbers env T) (b : Numbers env S)
    (e : I → Equation) :
    UniformTree env (fun j => .calculate (T j) (S j) (e j)) := by
  intro G g
  obtain ⟨u,p⟩ := a.quoted
  obtain ⟨v,q⟩ := b.quoted
  obtain ⟨z,c⟩ := g
  exact ⟨cell 0 (label 27 (AddressCode.pair u v)) z
    AddressCode.nil AddressCode.nil,fun j =>
    cellEq 0 (labelEq 27 (pairEq (p j) (q j))) (c j) (numeralEval _ _) (numeralEval _ _)⟩

theorem nonzero (a : Numbers env T)
    (e : I → Equation) :
    UniformTree env (fun j => .nonzero (T j) (e j)) := by
  intro G g
  obtain ⟨u,p⟩ := a.quoted
  obtain ⟨z,c⟩ := g
  exact ⟨cell 0 (label 28 u) z
    AddressCode.nil AddressCode.nil,fun j =>
    cellEq 0 (labelEq 28 (p j)) (c j) (numeralEval _ _) (numeralEval _ _)⟩

theorem rowEq (a : Numbers env T) (b : Numbers env S) (x : Values env K)
    (e : I → Equation) :
    UniformTree env (fun j => .rowEq (T j) (S j) (K j) (e j)) := by
  intro G g
  obtain ⟨u,p⟩ := a.quoted
  obtain ⟨v,q⟩ := b.quoted
  obtain ⟨w,r⟩ := x.literal
  obtain ⟨z,c⟩ := g
  exact ⟨cell 0 (label 29 (AddressCode.pair u (AddressCode.pair v w))) z
    AddressCode.nil AddressCode.nil,fun j =>
    cellEq 0 (labelEq 29 (pairEq (p j) (pairEq (q j) (r j)))) (c j) (numeralEval _ _) (numeralEval _ _)⟩
end Forms

theorem Numbers.failure (t : Numbers env T) :
    Forms env (fun j => Rows.failure (T j)) :=
  ((t.row (Values.const 1)).and
    ((t.row (Values.const 0)).and (Forms.const (sameAt 1 0).neg))).ex.ex

end TimeTravelZF.Arithmetic.Certificate.Varying