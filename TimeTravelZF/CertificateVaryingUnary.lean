import TimeTravelZF.CertificateVaryingNext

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
def childCtx (d : Bool) (p o : Nat) (t : Num) (Γ : Ctx) :=
  let a := ArithTransfer.value (o+1) 0 t
  let r := represents (subTerm Signed.Term.var t) 0
  if d then a.neg :: r :: Γ.map F.lift
  else r.neg :: a :: Rows.successor (p+1) 0 :: Γ.map F.lift

structure Next (p : Nat) (d : Bool) where
  n : Nat
  m : Nat
  o : Nat
  t : Num
  Γ : Ctx
  ho : 2 ≤ o
  hi : width (subTerm Signed.Term.var t) ≤ m
  hp : p < n
  pos : (if d then represents (.succ (subTerm Signed.Term.var t)) p
    else ArithTransfer.value o p (.succ t)) ∈ Γ
  neg : (if d then ArithTransfer.value o p (.succ t)
    else represents (.succ (subTerm Signed.Term.var t)) p).neg ∈ Γ
  prev : Der (n+1) m (childCtx d p o t Γ)

namespace Next
variable {p : Nat}
def data (j : Next p d) := input d j.o p (.succ j.t) j.Γ
def child (j : Next p d) := program (addr j.prev.erase (childCtx d p j.o j.t j.Γ))
def vars (j : Next p d) := three j.data j.child 0
theorem context (p : Nat) (d : Bool) : Context (@vars d p) Next.Γ :=
  ⟨contextAt (.var 0),fun _ => contextEq (tEq _ _ _)⟩
theorem term : Numbers (@vars d p) Next.t := by
  refine ⟨rest (number (.var 0)),fun j => ?_⟩
  have e : eval (vars j) (.var 0) = input d j.o p (.succ j.t) j.Γ := tEq _ _ _
  rw [restEval,numberEq e,Signed.Term.code,sndNode]
theorem formula : Forms (@vars d p) (fun j => ArithTransfer.value (j.o+1) 0 j.t) := by
  have o : Values (@vars d p) Next.o := ⟨offsetAt (.var 0),fun _ => offsetEq (tEq _ _ _)⟩
  exact term.valueAt o.next (fun j => Nat.le.step j.ho) 0 (by decide)
theorem supplied : Address (@vars d p) (fun j => childCtx d p j.o j.t j.Γ)
    (fun j => j.prev.erase) := ⟨.var 1,fun _ => rfl⟩

def read (j : Next p false) :=
  readNext (A := ArithTransfer.value (j.o+1) 0 j.t) j.hi j.hp j.pos j.neg j.prev
def give (j : Next p true) :=
  giveNext (A := ArithTransfer.value (j.o+1) 0 j.t) j.hi j.hp j.pos j.neg j.prev
structure Wrap (r : Term 3) (p : Nat) : Prop where
  readEq : ∀ j : Next p false, eval j.vars r = program (addr j.read.erase j.Γ)
  giveEq : ∀ j : Next p true, eval j.vars r = program (addr j.give.erase j.Γ)

theorem fixedPosition (p : Nat) : ∃ r, Wrap r p := by
  obtain ⟨x,l⟩ := nextRead Next.n Next.m p term.identity formula (context p false)
    Next.hi Next.hp (fun j => j.pos) (fun j => j.neg) Next.prev supplied (context p false)
  obtain ⟨y,r⟩ := nextGive Next.n Next.m p term.identity formula (context p true)
    Next.hi Next.hp (fun j => j.pos) (fun j => j.neg) Next.prev supplied (context p true)
  refine ⟨choose (flag (.var 0)) x y,?_,?_⟩
  · intro j
    have e : eval j.vars (.var 0) = input false j.o p (.succ j.t) j.Γ := rfl
    rw [Traversal.select,flagValue e,ite_eq_left (show false.toNat = 0 by rfl)]
    exact l j
  · intro j
    have e : eval j.vars (.var 0) = input true j.o p (.succ j.t) j.Γ := rfl
    rw [Traversal.select,flagValue e,ite_eq_right (show true.toNat ≠ 0 by decide)]
    exact r j

theorem generate : ∃ r, ∀ p, p ≤ 1 → Wrap r p := by
  obtain ⟨x,l⟩ := fixedPosition 0
  obtain ⟨y,r⟩ := fixedPosition 1
  refine ⟨choose (position (.var 0)) x y,?_⟩
  intro p hp
  constructor
  · intro j
    have e : eval j.vars (.var 0) = input false j.o p (.succ j.t) j.Γ := rfl
    rw [Traversal.select,positionEq e]
    rcases show p = 0 ∨ p = 1 by omega with rfl | rfl
    · exact l.readEq j
    · exact r.readEq j
  · intro j
    have e : eval j.vars (.var 0) = input true j.o p (.succ j.t) j.Γ := rfl
    rw [Traversal.select,positionEq e]
    rcases show p = 0 ∨ p = 1 by omega with rfl | rfl
    · exact l.giveEq j
    · exact r.giveEq j
end Next
end TermCode

end TimeTravelZF.Arithmetic.Certificate.Varying