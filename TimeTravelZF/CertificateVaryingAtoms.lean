import TimeTravelZF.CertificateVaryingAtom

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
namespace Atomic
variable {c : Test}
namespace Job

def read (j : Job c false) :=
  ((atomProof c j.a j.b).read j.data j.ht j.hk j.least j.pos j.neg).erase

def give (j : Job c true) :=
  ((atomProof c j.a j.b).give j.data j.ht j.hk j.least j.pos j.neg).erase

theorem readEq (j : Job c false) :
    j.read = readShell 0 j.a j.b (c.objTest 1 0) j.Γ
      (leftBranch (c.objTest 1 0) false j.data j.operands.1 j.b).erase
      (rightBranch (c.objTest 1 0) false j.data j.a j.operands.2).erase j.readEnd.erase := by
  have pos : object j.k (ArithTransfer.atom c j.a j.b) ∈ j.Γ := j.pos
  rw [objectAtom] at pos
  exact readTwoEq j.data j.operands.1 j.operands.2 pos j.readEnd

theorem giveEq (j : Job c true) :
    j.give = giveShell j.n j.m 0 j.a j.b (c.objTest 1 0) j.Γ
      (leftBranch (c.objTest 1 0) true j.data j.operands.1 j.b).erase
      (rightBranch (c.objTest 1 0) true j.data j.a j.operands.2).erase j.giveEnd.erase := by
  have bad : (object j.k (ArithTransfer.atom c j.a j.b)).neg ∈ j.Γ := j.neg
  rw [objectAtom] at bad
  exact giveTwoEq j.data j.operands.1 j.operands.2 bad j.giveEnd

structure Handles (c : Test) (r : Term 3) : Prop where
  read : ∀ j : Job c false, eval j.vars r = program (addr j.read j.Γ)
  give : ∀ j : Job c true, eval j.vars r = program (addr j.give j.Γ)

theorem assemble (c : Test) (runs : ∀ i, TermCode.Both f i) : ∃ r, Handles c r := by
  have a := pairContext (c := c) (d := false)
  have b := pairContext (c := c) (d := true)
  obtain ⟨x,l⟩ := a.read (left runs) (right runs) readAddress a.outer
  obtain ⟨y,r⟩ := b.give Job.n Job.m (left runs) (right runs) giveAddress b.outer
  refine ⟨choose (Descend.flag (.var 0)) x y,?_,?_⟩
  · intro j
    rw [Traversal.select,Descend.flagEq j.start,ite_eq_left (show false.toNat = 0 by rfl),readEq]
    exact l j
  · intro j
    rw [Traversal.select,Descend.flagEq j.start,ite_eq_right (show true.toNat ≠ 0 by decide),giveEq]
    exact r j

def tag : Term 3 := first (arg (.var 0))

theorem equalTag (j : Job .equality d) : eval j.vars tag = 0 := by
  rw [tag,firstEval,arg,restEval,firstEval,j.start,state,fstNode,ArithTransfer.atom,
    Signed.Formula.code,sndNode,Signed.Atom.code,fstNode]

theorem lessTag (j : Job .membership d) : eval j.vars tag = 1 := by
  rw [tag,firstEval,arg,restEval,firstEval,j.start,state,fstNode,ArithTransfer.atom,
    Signed.Formula.code,sndNode,Signed.Atom.code,fstNode]

theorem dispatch : ∃ r, ∀ c, Handles c r := by
  obtain ⟨f,h⟩ := TermCode.uniform
  obtain ⟨x,l⟩ := assemble .equality h
  obtain ⟨y,r⟩ := assemble .membership h
  refine ⟨choose tag x y,?_⟩
  intro c
  cases c with
  | equality =>
    constructor <;> intro j <;> rw [Traversal.select,equalTag,ite_eq_left rfl]
    · exact l.read j
    · exact l.give j
  | membership =>
    constructor <;> intro j <;> rw [Traversal.select,lessTag,ite_eq_right (by decide : 1 ≠ 0)]
    · exact r.read j
    · exact r.give j
end Job

theorem atoms : ∃ r, Descend.Atoms r := by
  obtain ⟨r,ok⟩ := Job.dispatch
  refine ⟨r,?_,?_⟩
  · intro q n m k Γ h ht hk l a b
    cases q with
    | eq u v => exact (ok .equality).read ⟨n,m,k,u,v,Γ,h,ht,hk,l,a,b⟩
    | lt u v => exact (ok .membership).read ⟨n,m,k,u,v,Γ,h,ht,hk,l,a,b⟩
  · intro q n m k Γ h ht hk l a b
    cases q with
    | eq u v => exact (ok .equality).give ⟨n,m,k,u,v,Γ,h,ht,hk,l,a,b⟩
    | lt u v => exact (ok .membership).give ⟨n,m,k,u,v,Γ,h,ht,hk,l,a,b⟩

end Atomic
end TermCode
end TimeTravelZF.Arithmetic.Certificate.Varying