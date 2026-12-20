import TimeTravelZF.CertificateVaryingFlexible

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

theorem Values.mem (h : Values env K) (x : Nat) : Forms env (fun j => F.mem x (K j)) := by
  obtain ⟨y,e⟩ := h
  refine ⟨cons (.numeral 1) (.binary .pairCode (.numeral x) y),fun j => ?_⟩
  rw [consEval,numeralEval,binaryEval,numeralEval,e,eval_pairCode]; rfl

theorem Values.missing (h : Values env K) (i : Num) :
    Forms env (fun j => Rows.missing i (K j+1)) :=
  h.inductiveSet.and ((Forms.const (.row i 0)).and h.next.member.neg).ex

theorem moveTree (a b : I → Nat) (h : Context env G) (w : Values env K)
    (hi : ∀ j, 0 < a j) (hk : ∀ j, 1 < a j) (eq : ∀ j, sameAt 1 0 ∈ G j)
    (pos : ∀ j, belongsAt 0 (K j+1) ∈ G j) (bad : ∀ j, (belongsAt 1 (K j+1)).neg ∈ G j) :
    UniformTree env (fun j =>
      (transportLeft (m := b j) (hi j) (hk j) (eq j) (pos j) (bad j)).erase) := by
  direct_tree h
  all_goals try intro j; simp only [inst,rename,renameSameAt,ZF.push_zero,ZF.push_succ,id_eq] <;> rfl

  · exact (w.next.next.mem 0).and (Forms.const _)
  · exact w.next.next.mem 0
  · exact (w.next.next.next.mem 0).and (Forms.const _)
  · simp only [inst,rename,renameSameAt,ZF.push_zero,ZF.push_succ,id_eq]
    exact (w.next.next.mem 0).and (Forms.const _)

theorem includeTree (a b : I → Nat) (_h : Context env G) (w : Values env K) (i : Num)
    (hx : ∀ j, 0 < a j) (ind : ∀ j, inductiveSet (K j+1) ∈ G j)
    (r : ∀ j, F.row i 0 ∈ G j) (bad : ∀ j, (belongsAt 0 (K j+1)).neg ∈ G j)
    (ok : ∀ j, (Rows.missing i (K j+1)).neg ∈ G j) :
    UniformTree env (fun j =>
      (includeRow (m := b j) (hx j) (ind j) (r j) (bad j) (ok j)).erase) := by
  direct_tree _h
  all_goals try intro j; simp only [inst,rename,renameBelongs,ZF.push_zero,ZF.push_succ,id_eq] <;> rfl

  · exact w.inductiveSet
  · exact ((Forms.const _).and w.next.member.neg).ex
  · exact (Forms.const _).and w.next.member.neg
  · simp only [inst,rename,renameBelongs,ZF.push_zero,ZF.push_succ,id_eq]
    exact (Forms.const _).and w.member.neg
  · exact w.member.neg

end TimeTravelZF.Arithmetic.Certificate.Varying