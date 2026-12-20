import TimeTravelZF.CertificateVaryingMove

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

theorem Values.emptyPart (w : Values env K) :
    Forms env (fun j => containsEmpty (K j+1)) :=
  (w.next.member.and (Forms.const _)).ex
theorem Values.nextPart (w : Values env K) :
    Forms env (fun j => hasNext 0 (K j+1)) :=
  (w.next.member.and (Forms.const _)).ex
theorem Values.closedPart (w : Values env K) :
    Forms env (fun j => closed (K j+1)) :=
  (w.next.member.imp w.next.nextPart).all

theorem instantiateNext (k : Nat) :
    ((belongsAt 0 (k+1)).imp (hasNext 0 (k+1))).inst 0 =
      (belongsAt 0 k).imp (hasNext 0 k) := by
  simp only [hasNext,Rows.successor,alternative,inst,all,F.iff,imp,rename,renameBelongs,renameSameAt]
  rfl

set_option maxHeartbeats 1200000 in
theorem rowsTree (a b : I → Nat) (h : Context env G) (w : Values env K)
    (hw : ∀ j, K j+1 < a j) (hx : ∀ j, 0 < a j) (hi : ∀ j, width (.var 0) ≤ b j)
    (ind : ∀ j, inductiveSet (K j+1) ∈ G j)
    (r : ∀ j, F.row (.var 0) 0 ∈ G j) (bad : ∀ j, (belongsAt 0 (K j+1)).neg ∈ G j) :
    UniformTree env (fun j =>
      (Rows.allRows (hw j) (hx j) (hi j) (ind j) (r j) (bad j)).erase) := by
  have miss := w.missing (.var 0)
  have sub : Forms env (fun j => (Rows.missing (.var 0) (K j+1)).substN (under nextVar)) := by
    simp only [substMissing]; exact miss
  have test := (Forms.const (.lt (.var 0) (.var 1))).and sub
  have least := miss.and test.exN.neg
  have test' := (Forms.const (.lt (.var 0) (.var 2))).and sub
  have left := (Forms.const (.row (.var 0) 0)).and w.next.member.neg
  have right := (Forms.const (.row (.var 1) 0)).and w.next.member.neg
  have step := w.next.next.next.member.imp w.next.next.next.nextPart
  have body := w.next.next.member.imp w.next.next.nextPart
  change UniformTree env (fun j =>
    (Rows.allRows (hw j) (hx j) (hi j) (ind j) (r j) (bad j)).erase)
  direct_tree h
  · exact miss
  · exact least.exN
  · exact least
  · exact test.exN.neg
  · exact least.exN
  · exact w.inductiveSet
  · exact left.ex
  · exact left
  · exact w.next.member.neg
  · intro j; simp only [List.map_cons,liftInductive]
  · exact w.next.inductiveSet
  · exact w.next.emptyPart
  · exact w.next.closedPart
  · exact w.next.next.member.and (Forms.const _)
  · exact w.next.next.member
  · exact w.next.emptyPart
  · exact w.next.inductiveSet
  · exact (w.next.next.next.next.mem 0).and (Forms.const _)
  · exact w.next.next.next.next.mem 0
  · exact (w.next.next.next.next.next.mem 0).and (Forms.const _)
  · simp only [inst,rename,renameSameAt,ZF.push_zero,ZF.push_succ,id_eq]
    exact (w.next.next.next.next.mem 0).and (Forms.const _)
  iterate 3
    · intro j; apply sameTail
      simp only [inst,rename,renameSameAt,renameBelongs,ZF.push_zero,ZF.push_succ,id_eq] <;> rfl
  · intro j; simp only [List.map_cons]
  · simp only [substMissing]; exact test'
  · simp only [instN,substMissing,substN]; exact test
  · intro j; apply sameTail; rw [cancelN]
  · exact sub
  · intro j; rfl
  · exact test.neg
  · simp only [F.liftN,substMissing]; exact w.missing (.var 1)
  · simp only [substMissing]; exact test'.exN.neg
  · simp only [F.liftN,substMissing,substN]; exact least.exN
  · exact right.ex
  · exact right
  · exact sub.neg
  · intro j; simp only [List.map_cons,liftInductive]
  · exact w.next.next.emptyPart
  · exact w.next.next.closedPart
  · exact step.neg
  · change Forms env (fun j => (((belongsAt 0 (K j+1+2+1)).imp (hasNext 0 (K j+1+2+1))).inst 0).neg)
    simp only [instantiateNext]; exact body.neg
  · simp only [instantiateNext]; exact body
  · exact step.all
  · intro j; apply sameTail; exact instantiateNext _
  · exact w.next.next.nextPart.neg
  · exact w.next.next.nextPart
  · exact body
  · exact w.next.next.next.member.and (Forms.const _)
  · exact w.next.next.next.member
  · exact w.next.next.nextPart
  · exact (w.next.next.next.next.next.mem 0).and (Forms.const _)
  · exact w.next.next.next.next.next.mem 0
  · exact (w.next.next.next.next.next.next.mem 0).and (Forms.const _)
  · simp only [inst,rename,renameSameAt,ZF.push_zero,ZF.push_succ,id_eq]
    exact (w.next.next.next.next.next.mem 0).and (Forms.const _)
  iterate 5
    · intro j; apply sameTail
      simp only [inst,F.iff,imp,alternative,rename,renameSameAt,renameBelongs,
        ZF.push_zero,ZF.push_succ,id_eq] <;> rfl
  · exact w.next.next.inductiveSet
  · exact ((Forms.const _).and w.next.next.next.member.neg).ex
  · exact (Forms.const _).and w.next.next.next.member.neg
  · simp only [inst,rename,renameBelongs,ZF.push_zero,ZF.push_succ,id_eq]
    exact (Forms.const _).and w.next.next.member.neg
  · intro j; apply sameTail; simp only [inst,rename,renameBelongs,ZF.push_zero,ZF.push_succ,id_eq]
  · exact w.next.next.member.neg
  · intro j; rfl
  · simp only [instN,substMissing]; exact miss
  · simp only [inst,rename,renameBelongs,ZF.push_zero,ZF.push_succ,id_eq]
    exact (Forms.const _).and w.member.neg
  · intro j; apply sameTail; simp only [inst,rename,renameBelongs,ZF.push_zero,ZF.push_succ,id_eq]
  · exact w.member.neg

end TimeTravelZF.Arithmetic.Certificate.Varying