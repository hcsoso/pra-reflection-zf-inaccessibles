import TimeTravelZF.CertificateVaryingArgument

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
structure Use (x : Nat) (d : Bool) where
  n : Nat
  m : Nat
  o : Nat
  i : Nat
  Γ : Ctx
  l : Nat
  r : Nat
  hx : x < n
  hy : i+o < n
  hi : width (.var i) ≤ m
  arg : represents (.var i) (i+o) ∈ Γ
  pos : (if d then represents (.var i) x else sameAt x (i+o)) ∈ Γ
  neg : (if d then sameAt x (i+o) else represents (.var i) x).neg ∈ Γ

namespace Use
variable {p : Nat}
def vars (j : Use p d) := three (input d j.o p (.var j.i) j.Γ) j.l j.r
theorem context (p : Nat) (d : Bool) : Context (@vars d p) (fun j => j.Γ) :=
  ⟨contextAt (.var 0),fun _ => contextEq (tEq _ _ _)⟩
theorem index : Values (@vars d p) (fun j => j.i) := by
  refine ⟨rest (number (.var 0)),fun j => ?_⟩
  have e : eval (vars j) (.var 0) = input d j.o p (.var j.i) j.Γ := tEq _ _ _
  rw [restEval,numberEq e,Signed.Term.code,sndNode]
theorem shifted : Values (@vars d p) (fun j => j.i+j.o) :=
  index.plus ⟨offsetAt (.var 0),fun _ => offsetEq (tEq _ _ _)⟩

theorem generate (x : Nat) : ∃ r, ∀ z, Leaf r x (.var z) := by
  obtain ⟨l,a⟩ := readArgument Use.n Use.m x shifted index.variable (context x false)
    Use.hx Use.hy Use.arg (fun j => j.pos) (fun j => j.neg) (context x false)
  obtain ⟨r,b⟩ := giveArgument Use.n Use.m x shifted index.variable (context x true)
    Use.hi Use.hx Use.hy Use.arg (fun j => j.pos) (fun j => j.neg) (context x true)
  refine ⟨choose (flag (.var 0)) l r,fun z => ⟨?_,?_⟩⟩
  · intro n m k o Γ h ht hp u v i j
    rw [Traversal.select,flagValue (tEq _ _ _),ite_eq_left (show false.toNat = 0 by rfl)]
    change z < k at ht
    exact a ⟨n,m,o,z,Γ,i,j,hp,Nat.lt_of_lt_of_le (Nat.add_lt_add_right ht o) h.bound,
      h.fits z ht,h.arg z ht,u,v⟩
  · intro n m k o Γ h ht hp u v i j
    rw [Traversal.select,flagValue (tEq _ _ _),ite_eq_right (show true.toNat ≠ 0 by decide)]
    change z < k at ht
    exact b ⟨n,m,o,z,Γ,i,j,hp,Nat.lt_of_lt_of_le (Nat.add_lt_add_right ht o) h.bound,
      h.fits z ht,h.arg z ht,u,v⟩
end Use

theorem variableLeaf : ∃ r, ∀ p, p ≤ 1 → ∀ i, Leaf r p (.var i) := by
  obtain ⟨l,a⟩ := Use.generate 0
  obtain ⟨r,b⟩ := Use.generate 1
  refine ⟨choose (position (.var 0)) l r,?_⟩
  intro p hp z
  constructor
  · intro n m k o Γ h ht hz u v i j
    rw [Traversal.select,positionEq (tEq _ _ _)]
    rcases show p = 0 ∨ p = 1 by omega with rfl | rfl
    · exact (a z).read h ht hz u v i j
    · exact (b z).read h ht hz u v i j
  · intro n m k o Γ h ht hz u v i j
    rw [Traversal.select,positionEq (tEq _ _ _)]
    rcases show p = 0 ∨ p = 1 by omega with rfl | rfl
    · exact (a z).give h ht hz u v i j
    · exact (b z).give h ht hz u v i j
end TermCode

end TimeTravelZF.Arithmetic.Certificate.Varying