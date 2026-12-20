import TimeTravelZF.CertificateVaryingUnary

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

structure Step (p : Nat) (d : Bool) where
  o : Nat
  t : Num
  Γ : Ctx
  lo : 2 ≤ o

namespace Step
def vars (j : Step p d) := single (input d j.o p (.succ j.t) j.Γ)
theorem term : Numbers (@vars d p) Step.t := by
  refine ⟨rest (number (.var 0)),fun j => ?_⟩
  have e : eval (vars j) (.var 0) = input d j.o p (.succ j.t) j.Γ := sEq _
  rw [restEval,numberEq e,Signed.Term.code,sndNode]
theorem offset : Values (@vars d p) Step.o :=
  ⟨offsetAt (.var 0),fun _ => offsetEq (sEq _)⟩
theorem context : Context (@vars d p) Step.Γ :=
  ⟨contextAt (.var 0),fun _ => contextEq (sEq _)⟩
theorem child : Context (@vars d p) (fun j => childCtx d p j.o j.t j.Γ) := by
  have r := (term (p := p) (d := d)).identity.representative (Values.const 0)
  have v := (term (p := p) (d := d)).valueAt offset.next (fun j => Nat.le.step j.lo) 0 (by decide)
  cases d with
  | false => exact r.neg.add (v.add (context.object.add (Rows.successor (p+1) 0)))
  | true => exact v.neg.add (r.add context.object)
end Step

def Goes (u : Term 1) (p : Nat) (d : Bool) :=
  ∀ (o : Nat) (q : Num) (Γ : Ctx), 2 ≤ o →
    eval (single (input d o p (.succ q) Γ)) u = input d (o+1) 0 q (childCtx d p o q Γ)

theorem stepAt (p : Nat) (d : Bool) : ∃ u, Goes u p d := by
  obtain ⟨x,e⟩ := Step.term (p := p) (d := d)
  obtain ⟨y,h⟩ := (Step.offset (p := p) (d := d)).next
  obtain ⟨z,w⟩ := Step.child (p := p) (d := d)
  refine ⟨cons x (cons (.numeral d.toNat) (cons (.numeral 0) (cons y z))),?_⟩
  intro o q Γ ho
  let j : Step p d := ⟨o,q,Γ,ho⟩
  change eval j.vars _ = _
  rw [consEval,consEval,consEval,consEval,numeralEval,numeralEval,e,h,w]
  rfl

theorem stepAtPosition (p : Nat) : ∃ u, ∀ d, Goes u p d := by
  obtain ⟨x,l⟩ := stepAt p false
  obtain ⟨y,r⟩ := stepAt p true
  refine ⟨choose (flag (.var 0)) x y,?_⟩
  intro d o q Γ ho
  rw [Traversal.select,flagValue (sEq _)]
  cases d
  · exact l o q Γ ho
  · exact r o q Γ ho

theorem stepCode : ∃ u, ∀ p, p ≤ 1 → ∀ d, Goes u p d := by
  obtain ⟨x,l⟩ := stepAtPosition 0
  obtain ⟨y,r⟩ := stepAtPosition 1
  refine ⟨choose (position (.var 0)) x y,?_⟩
  intro p hp d o q Γ ho
  rw [Traversal.select,positionEq (sEq _)]
  rcases show p = 0 ∨ p = 1 by omega with rfl | rfl
  · exact l d o q Γ ho
  · exact r d o q Γ ho

end TermCode
end TimeTravelZF.Arithmetic.Certificate.Varying