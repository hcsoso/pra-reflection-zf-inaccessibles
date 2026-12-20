import TimeTravelZF.CertificateVaryingGive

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

theorem zeroRead (a b : I → Nat) (x : Nat) (h : Context env G)
    (hx : ∀ j, x < a j) (p : ∀ j, vacant x ∈ G j)
    (q : ∀ j, (represents .zero x).neg ∈ G j) :
    UniformTree env (fun j => (toZero (m := b j) (hx j) (p j) (q j)).erase) := by
  direct_tree h
  all_goals
    intro j
    apply sameTail
    simp only [inst,rename,renameSameAt,renameBelongs,ZF.push_zero,ZF.push_succ,id_eq] <;> rfl

theorem zeroGive (a b : I → Nat) (x : Nat) (h : Context env G)
    (hx : ∀ j, x < a j) (p : ∀ j, represents .zero x ∈ G j)
    (q : ∀ j, (vacant x).neg ∈ G j) :
    UniformTree env (fun j => (Rows.fromZero (m := b j) (hx j) (p j) (q j)).erase) := by
  direct_tree h
  all_goals
    intro j
    apply sameTail
    simp only [inst,rename,renameSameAt,renameBelongs,ZF.push_zero,ZF.push_succ,id_eq] <;> rfl

namespace TermCode
def input (d : Bool) (offset x : Nat) (t : Num) (Γ : Ctx) :=
  node t.code (node d.toNat (node x (node offset (ctxCode Γ))))
def Handles (r : Term 3) (d : Bool) (x : Nat) (t : Num) (offset : Nat) (Γ : Ctx) (u : Tree) :=
  ∀ l k, eval (three (input d offset x t Γ) l k) r = program (addr u Γ)

structure Zero (x : Nat) (d : Bool) where
  n : Nat
  m : Nat
  offset : Nat
  Γ : Ctx
  l : Nat
  r : Nat
  hx : x < n
  pos : (if d then represents .zero x else vacant x) ∈ Γ
  neg : (if d then vacant x else represents .zero x).neg ∈ Γ

def Zero.evalAt {x : Nat} (j : Zero x d) := three (input d j.offset x .zero j.Γ) j.l j.r

def number (u : Term n) := first u
def position (u : Term n) := first (rest (rest u))
def offsetAt (u : Term n) := first (rest (rest (rest u)))
def contextAt (u : Term n) := rest (rest (rest (rest u)))

variable {o p : Nat} {t' : Num}
theorem numberEq (h : eval ρ x = input d o p t' Γ) : eval ρ (number x) = t'.code := by
  rw [number,firstEval,h,input,fstNode]
theorem flagValue (h : eval ρ x = input d o p t' Γ) : eval ρ (flag x) = d.toNat := by
  rw [flag,firstEval,restEval,h,input,sndNode,fstNode]
theorem positionEq (h : eval ρ x = input d o p t' Γ) : eval ρ (position x) = p := by
  rw [position,firstEval,restEval,restEval,h,input,sndNode,sndNode,fstNode]
theorem offsetEq (h : eval ρ x = input d o p t' Γ) : eval ρ (offsetAt x) = o := by
  rw [offsetAt,firstEval,restEval,restEval,restEval,h,input,sndNode,sndNode,sndNode,fstNode]
theorem contextEq (h : eval ρ x = input d o p t' Γ) : eval ρ (contextAt x) = ctxCode Γ := by
  rw [contextAt,restEval,restEval,restEval,restEval,h,input,sndNode,sndNode,sndNode,sndNode]

theorem Zero.context (x : Nat) (d : Bool) :
    Context (@Zero.evalAt d x) (fun j => j.Γ) :=
  ⟨contextAt (.var 0),fun _ => contextEq (tEq _ _ _)⟩

structure Leaf (r : Term 3) (p : Nat) (t : Num) : Prop where
  read : ∀ {n m k o : Nat} {Γ : Ctx} (h : Inputs n m k o Signed.Term.var Γ)
    (ht : t.arity ≤ k) (hp : p < n) (a : value o p t ∈ Γ)
    (b : (represents (subTerm Signed.Term.var t) p).neg ∈ Γ),
    Handles r false p t o Γ (((terms t).read h ht hp a b).erase)
  give : ∀ {n m k o : Nat} {Γ : Ctx} (h : Inputs n m k o Signed.Term.var Γ)
    (ht : t.arity ≤ k) (hp : p < n) (a : represents (subTerm Signed.Term.var t) p ∈ Γ)
    (b : (value o p t).neg ∈ Γ),
    Handles r true p t o Γ (((terms t).give h ht hp a b).erase)

theorem zero (x : Nat) : ∃ r, Leaf r x .zero := by
  obtain ⟨l,a⟩ := zeroRead Zero.n Zero.m x (Zero.context x false)
    Zero.hx (fun j => j.pos) (fun j => j.neg) (Zero.context x false)
  obtain ⟨r,b⟩ := zeroGive Zero.n Zero.m x (Zero.context x true)
    Zero.hx (fun j => j.pos) (fun j => j.neg) (Zero.context x true)
  refine ⟨choose (flag (.var 0)) l r,?_,?_⟩
  · intro n m k o Γ h ht hp u v i j
    rw [Traversal.select,flagValue (tEq _ _ _),ite_eq_left (show false.toNat = 0 by rfl)]
    exact a ⟨n,m,o,Γ,i,j,hp,u,v⟩
  · intro n m k o Γ h ht hp u v i j
    rw [Traversal.select,flagValue (tEq _ _ _),ite_eq_right (show true.toNat ≠ 0 by decide)]
    exact b ⟨n,m,o,Γ,i,j,hp,u,v⟩

theorem zeroLeaf : ∃ r, ∀ p, p ≤ 1 → Leaf r p .zero := by
  obtain ⟨l,a⟩ := zero 0
  obtain ⟨r,b⟩ := zero 1
  refine ⟨choose (position (.var 0)) l r,?_⟩
  intro p hp
  constructor
  · intro n m k o Γ h ht hz u v i j
    rw [Traversal.select,positionEq (tEq _ _ _)]
    rcases show p = 0 ∨ p = 1 by omega with rfl | rfl
    · exact a.read h ht hz u v i j
    · exact b.read h ht hz u v i j
  · intro n m k o Γ h ht hz u v i j
    rw [Traversal.select,positionEq (tEq _ _ _)]
    rcases show p = 0 ∨ p = 1 by omega with rfl | rfl
    · exact a.give h ht hz u v i j
    · exact b.give h ht hz u v i j

end TermCode
end TimeTravelZF.Arithmetic.Certificate.Varying