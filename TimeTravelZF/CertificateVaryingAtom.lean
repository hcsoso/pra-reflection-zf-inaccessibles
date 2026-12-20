import TimeTravelZF.CertificateVaryingTerms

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

structure Job (c : Test) (d : Bool) where
  n : Nat
  m : Nat
  k : Nat
  a : Num
  b : Num
  Γ : Ctx
  data : Inputs n m k 0 Signed.Term.var Γ
  ht : (ArithTransfer.atom c a b).arity ≤ k
  hk : k < n
  least : leastInductive k ∈ Γ
  pos : side d k (ArithTransfer.atom c a b) ∈ Γ
  neg : (side (!d) k (ArithTransfer.atom c a b)).neg ∈ Γ

namespace Job
def vars (j : Job c d) :=
  three (state d j.k (ArithTransfer.atom c j.a j.b) j.Γ) 0 0

theorem start (j : Job c d) :
    eval j.vars (.var 0) = state d j.k (ArithTransfer.atom c j.a j.b) j.Γ := rfl

theorem operands (j : Job c d) : j.a.arity ≤ j.k ∧ j.b.arity ≤ j.k := by
  have h := j.ht
  rwa [atomArity,Nat.max_le] at h

theorem pairContext : PairContext (@vars d c) (fun _ => 0) Job.a Job.b
    (fun _ => c.objTest 1 0) Job.Γ := by
  have pairValue : Values (@vars d c) (fun j => pair j.a.code j.b.code) := by
    refine ⟨rest (arg (.var 0)),fun j => ?_⟩
    rw [restEval,arg,restEval,firstEval,j.start,state,fstNode]
    cases c <;> rw [ArithTransfer.atom,Signed.Formula.code,sndNode,Signed.Atom.code,sndNode]
  exact ⟨Values.const _,pairValue.leftOfPair,pairValue.rightOfPair,Forms.const _,
    ⟨localCtx (.var 0),fun j => ctxEq j.start⟩⟩

theorem left (runs : ∀ i, TermCode.Both f i) :
    Address (@vars d c) (fun j => leftCtx d 0 j.a j.b (c.objTest 1 0) j.Γ)
      (fun j => (leftBranch (c.objTest 1 0) d j.data j.operands.1 j.b).erase) := by
  have p := pairContext (c := c) (d := d)
  obtain ⟨x,hx⟩ := p.left
  obtain ⟨g,hg⟩ := p.leftChild d
  refine ⟨.binary f.execute x (cons x (cons (.numeral d.toNat)
    (cons (.numeral 1) (cons (.numeral 2) g)))),fun j => ?_⟩
  rw [binaryEval,consEval,consEval,consEval,consEval,numeralEval,numeralEval,numeralEval,hx,hg]
  exact Traversal.Rules.correct ((runs j.a).left d (c.objTest 1 0) j.data j.operands.1 j.b)

theorem right (runs : ∀ i, TermCode.Both f i) :
    Address (@vars d c) (fun j => rightCtx d 0 j.a j.b (c.objTest 1 0) j.Γ)
      (fun j => (rightBranch (c.objTest 1 0) d j.data j.a j.operands.2).erase) := by
  have p := pairContext (c := c) (d := d)
  obtain ⟨x,hx⟩ := p.right
  obtain ⟨g,hg⟩ := p.rightChild d
  refine ⟨.binary f.execute x (cons x (cons (.numeral d.toNat)
    (cons (.numeral 0) (cons (.numeral 2) g)))),fun j => ?_⟩
  rw [binaryEval,consEval,consEval,consEval,consEval,numeralEval,numeralEval,numeralEval,hx,hg]
  exact Traversal.Rules.correct ((runs j.b).right d (c.objTest 1 0) j.data j.a j.operands.2)

def ctx (j : Job c d) :=
  outCtx j.a j.b (if d then (c.objTest 1 0).neg else c.objTest 1 0) j.Γ

theorem context : Context (@vars d c) ctx := by
  have h := pairContext (c := c) (d := d)
  exact (h.left.identity.representative (Values.const 1)).add
    ((h.right.identity.representative (Values.const 0)).add
      (h.outer.object.object.add (if d then (c.objTest 1 0).neg else c.objTest 1 0)))

def readEnd (j : Job c false) : Der (j.n+2) j.m j.ctx := by
  have bad : (numeric Signed.Term.var (ArithTransfer.atom c j.a j.b)).neg ∈ j.Γ := j.neg
  have deny := upMem (upMem bad)
  simp only [lift, rename, fixNumeric] at deny
  rw [numAtom] at deny
  apply ArithTransfer.compare c (j.data.termWidth j.a j.operands.1)
    (j.data.termWidth j.b j.operands.2) (x := 1) (y := 0)
    (by omega) (by omega) (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  apply useIff (List.mem_cons_self ..) (List.mem_cons_of_mem _ (tail (List.mem_cons_self ..)))
  exact clash (List.mem_cons_self ..) (List.mem_cons_of_mem _ (tail (tail deny)))

def giveEnd (j : Job c true) : Der (j.n+2) j.m j.ctx := by
  have pos : numeric Signed.Term.var (ArithTransfer.atom c j.a j.b) ∈ j.Γ := j.pos
  have u := upMem (upMem pos)
  simp only [lift,fixNumeric] at u
  rw [numAtom] at u
  apply ArithTransfer.compare c (j.data.termWidth j.a j.operands.1)
    (j.data.termWidth j.b j.operands.2) (x := 1) (y := 0)
    (by omega) (by omega) (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  apply useReverse (List.mem_cons_self ..) (tail (tail u))
  exact clash (List.mem_cons_self ..) (tail (tail (List.mem_cons_self ..)))

theorem readAddress : Address (@vars false c) ctx (fun j => j.readEnd.erase) := by
  have h := context (c := c) (d := false)
  have args := pairContext (c := c) (d := false)
  have g := args.outer
  have t := args.left
  have s := args.right
  suffices u : UniformTree (@vars false c) (fun j => j.readEnd.erase) from u h
  cases c <;> replay_tree g
  all_goals
    try simp only [Test.numTest,AuxCode.unchanged]
    trace_rows t,s

theorem giveAddress : Address (@vars true c) ctx (fun j => j.giveEnd.erase) := by
  have h := context (c := c) (d := true)
  have args := pairContext (c := c) (d := true)
  have g := args.outer
  have t := args.left
  have s := args.right
  suffices u : UniformTree (@vars true c) (fun j => j.giveEnd.erase) from u h
  cases c <;> replay_tree g
  all_goals
    try simp only [Test.numTest,AuxCode.unchanged]
    trace_rows t,s
end Job
end Atomic
end TermCode
end TimeTravelZF.Arithmetic.Certificate.Varying