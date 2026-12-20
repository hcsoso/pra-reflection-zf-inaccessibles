import TimeTravelZF.CertificateVaryingBinary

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

def extract : (op : Op) → op.Extract
  | .plus => Op.extractAddition
  | .times => Op.extractMultiplication
def construct : (op : Op) → op.Construct
  | .plus => Op.addition
  | .times => Op.multiplication

theorem binaryTerms (op : Op) (a b : Num) :
    terms (op.result a b) = binaryProof (extract op) (construct op) (terms a) (terms b) := by
  cases op <;> rfl

structure Finish (op : Op) (p : Nat) (d : Bool) where
  n : Nat
  m : Nat
  k : Nat
  o : Nat
  a : Num
  b : Num
  Γ : Ctx
  data : Inputs n m k o Signed.Term.var Γ
  ha : a.arity ≤ k
  hb : b.arity ≤ k
  hp : p < n
  pos : (if d then represents (subTerm Signed.Term.var (op.result a b)) p
    else ArithTransfer.value o p (op.result a b)) ∈ Γ
  neg : (if d then ArithTransfer.value o p (op.result a b)
    else represents (subTerm Signed.Term.var (op.result a b)) p).neg ∈ Γ

namespace Finish
def vars (j : Finish op p d) := mergeInput op p d j.data j.ha j.hb
def test (op : Op) (p : Nat) := op.rel.test 1 0 (p+2)
def ctx (j : Finish op p d) :=
  outCtx j.a j.b (if d then (test op p).neg else test op p) j.Γ

theorem start (j : Finish op p d) :
    eval j.vars (.var 0) = input d j.o p (op.result j.a j.b) j.Γ := rfl

theorem pairContext : PairContext (@vars d p op) Finish.o Finish.a Finish.b
    (fun _ => test op p) Finish.Γ := by
  have pairValue : Values (@vars d p op) (fun j => pair j.a.code j.b.code) := by
    refine ⟨rest (number (.var 0)),fun j => ?_⟩
    rw [restEval,numberEq j.start]
    cases op <;> rw [Op.result,Signed.Term.code,sndNode]
  exact ⟨⟨offsetAt (.var 0),fun j => offsetEq j.start⟩,pairValue.leftOfPair,pairValue.rightOfPair,
    Forms.const _,⟨contextAt (.var 0),fun j => contextEq j.start⟩⟩

theorem context : Context (@vars d p op) ctx := by
  have h := pairContext (op := op) (p := p) (d := d)
  exact (h.left.identity.representative (Values.const 1)).add
    ((h.right.identity.representative (Values.const 0)).add
      (h.outer.object.object.add (if d then (test op p).neg else test op p)))

theorem left : Address (@vars d p op)
    (fun j => leftCtx d j.o j.a j.b (test op p) j.Γ)
    (fun j => (leftBranch (test op p) d j.data j.ha j.b).erase) := ⟨.var 1,fun _ => rfl⟩
theorem right : Address (@vars d p op)
    (fun j => rightCtx d j.o j.a j.b (test op p) j.Γ)
    (fun j => (rightBranch (test op p) d j.data j.a j.hb).erase) := ⟨.var 2,fun _ => rfl⟩

theorem arity (j : Finish op p d) : (op.result j.a j.b).arity ≤ j.k :=
  (binaryArity op j.a j.b).symm ▸ Nat.max_le.mpr ⟨j.ha,j.hb⟩

theorem denied (j : Finish op p false) :
    (represents (op.result (subTerm Signed.Term.var j.a) (subTerm Signed.Term.var j.b))
      (p+2)).neg ∈ j.ctx := by
  have z : (represents (subTerm Signed.Term.var (op.result j.a j.b)) p).neg ∈ j.Γ := j.neg
  have deny := upMem (upMem z)
  simp only [F.lift,rename,renameRep,Op.subResult] at deny
  exact List.mem_cons_of_mem _ (tail deny)

theorem present (j : Finish op p true) :
    represents (op.result (subTerm Signed.Term.var j.a) (subTerm Signed.Term.var j.b))
      (p+2) ∈ j.ctx := by
  have z : represents (subTerm Signed.Term.var (op.result j.a j.b)) p ∈ j.Γ := j.pos
  have rep := upMem (upMem z)
  rw [liftRep,liftRep,Op.subResult] at rep
  exact List.mem_cons_of_mem _ (tail rep)

def readEnd (j : Finish op p false) : Der (j.n+2) j.m j.ctx :=
  extract op (j.data.termWidth j.a j.ha) (j.data.termWidth j.b j.hb)
    (x := 1) (y := 0) (z := p+2) (Nat.succ_lt_succ (Nat.succ_pos _))
    (Nat.succ_pos _) (Nat.succ_lt_succ (Nat.succ_lt_succ j.hp))
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (tail (List.mem_cons_self ..)) j.denied
def giveEnd (j : Finish op p true) : Der (j.n+2) j.m j.ctx :=
  construct op (j.data.termWidth j.a j.ha) (j.data.termWidth j.b j.hb)
    (x := 1) (y := 0) (z := p+2) (Nat.succ_lt_succ (Nat.succ_pos _))
    (Nat.succ_pos _) (Nat.succ_lt_succ (Nat.succ_lt_succ j.hp))
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    j.present (tail (List.mem_cons_self ..))

def read (j : Finish op p false) :=
  ((terms (op.result j.a j.b)).read j.data j.arity j.hp j.pos j.neg).erase
def give (j : Finish op p true) :=
  ((terms (op.result j.a j.b)).give j.data j.arity j.hp j.pos j.neg).erase

theorem readEq (j : Finish op p false) :
    j.read = readShell j.o j.a j.b (test op p) j.Γ
      (leftBranch (test op p) false j.data j.ha j.b).erase
      (rightBranch (test op p) false j.data j.a j.hb).erase j.readEnd.erase := by
  have a : twoValues j.o j.a j.b (test op p) ∈ j.Γ := by
    unfold test; rw [← binaryValue]; exact j.pos
  rw [read,binaryTerms]
  exact readTwoEq j.data j.ha j.hb a j.readEnd

theorem giveEq (j : Finish op p true) :
    j.give = giveShell j.n j.m j.o j.a j.b (test op p) j.Γ
      (leftBranch (test op p) true j.data j.ha j.b).erase
      (rightBranch (test op p) true j.data j.a j.hb).erase j.giveEnd.erase := by
  have a : (twoValues j.o j.a j.b (test op p)).neg ∈ j.Γ := by
    unfold test; rw [← binaryValue]; exact j.neg
  rw [give,binaryTerms]
  exact giveTwoEq j.data j.ha j.hb a j.giveEnd
end Finish
end TermCode
end TimeTravelZF.Arithmetic.Certificate.Varying