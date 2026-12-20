import TimeTravelZF.CertificateVaryingFinish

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

variable {W : I → Tree}

variable {e : Engine}

namespace Finish
structure Ends (op : Op) (p : Nat) : Prop where
  read : Address (@vars false p op) ctx (fun j => j.readEnd.erase)
  give : Address (@vars true p op) ctx (fun j => j.giveEnd.erase)

structure Merge (r : Term 3) (op : Op) (p : Nat) : Prop where
  read : ∀ j : Finish op p false, eval j.vars r = program (addr j.read j.Γ)
  give : ∀ j : Finish op p true, eval j.vars r = program (addr j.give j.Γ)

theorem Ends.compile (s : Ends op p) : ∃ r, Merge r op p := by
  have a := pairContext (op := op) (p := p) (d := false)
  have b := pairContext (op := op) (p := p) (d := true)
  obtain ⟨x,l⟩ := a.read left right s.read a.outer
  obtain ⟨y,r⟩ := b.give Finish.n Finish.m left right s.give b.outer
  refine ⟨choose (flag (.var 0)) x y,?_,?_⟩
  · intro j
    rw [Traversal.select,flagValue j.start,ite_eq_left (show false.toNat = 0 by rfl),readEq]
    exact l j
  · intro j
    rw [Traversal.select,flagValue j.start,ite_eq_right (show true.toNat ≠ 0 by decide),giveEq]
    exact r j

theorem positions (s : ∀ p, p ≤ 1 → Ends op p) : ∃ r, ∀ p, p ≤ 1 → Merge r op p := by
  obtain ⟨x,l⟩ := (s 0 (by decide)).compile
  obtain ⟨y,r⟩ := (s 1 (by decide)).compile
  refine ⟨choose (position (.var 0)) x y,?_⟩
  intro p hp
  constructor
  · intro j
    rw [Traversal.select,positionEq j.start]
    rcases show p = 0 ∨ p = 1 by omega with rfl | rfl
    · exact l.read j
    · exact r.read j
  · intro j
    rw [Traversal.select,positionEq j.start]
    rcases show p = 0 ∨ p = 1 by omega with rfl | rfl
    · exact l.give j
    · exact r.give j

theorem generate (s : ∀ op p, p ≤ 1 → Ends op p) :
    ∃ r, ∀ op p, p ≤ 1 → Merge r op p := by
  obtain ⟨x,l⟩ := positions (s .plus)
  obtain ⟨y,r⟩ := positions (s .times)
  refine ⟨choose (operation (.var 0)) x y,?_⟩
  intro op p hp
  constructor
  · intro j
    rw [Traversal.select,operationEq j.start]
    cases op
    · exact (l p hp).read j
    · exact (r p hp).read j
  · intro j
    rw [Traversal.select,operationEq j.start]
    cases op
    · exact (l p hp).give j
    · exact (r p hp).give j
end Finish

theorem Children.binary (c : Children e) (op : Op)
    (merge : ∀ p, p ≤ 1 → Finish.Merge e.binary op p)
    (l : Both e.rules i₁) (r : Both e.rules i₂) : Both e.rules (op.result i₁ i₂) := by
  constructor
  · intro p n m k o Γ hp _ h ht hz pos neg
    rw [binaryArity,Nat.max_le] at ht
    exact c.run op h ht.1 ht.2 hp l r
      ((merge p hp).read ⟨n,m,k,o,i₁,i₂,Γ,h,ht.1,ht.2,hz,pos,neg⟩)
  · intro p n m k o Γ hp _ h ht hz pos neg
    rw [binaryArity,Nat.max_le] at ht
    exact c.run op h ht.1 ht.2 hp l r
      ((merge p hp).give ⟨n,m,k,o,i₁,i₂,Γ,h,ht.1,ht.2,hz,pos,neg⟩)

theorem traversal (s : ∀ op p, p ≤ 1 → Finish.Ends op p) :
    ∃ f : Rules, ∀ t, Both f t := by
  obtain ⟨b,m⟩ := Finish.generate s
  obtain ⟨e,g,c,rfl⟩ := install b
  refine ⟨e.rules,?_⟩
  intro t
  induction t with
  | var i => exact g.arg i
  | zero => exact g.zero
  | succ a h => exact g.succ h
  | add a b l r => exact c.binary .plus (m .plus) l r
  | mul a b l r => exact c.binary .times (m .times) l r

end TermCode
end TimeTravelZF.Arithmetic.Certificate.Varying