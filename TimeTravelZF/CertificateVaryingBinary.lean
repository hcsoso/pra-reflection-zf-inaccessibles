import TimeTravelZF.CertificateVaryingPairAddress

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

theorem Both.left (child : Both f i₁) (d : Bool) (C : F) (h : Inputs n m k o Signed.Term.var Γ)
    (ha : i₁.arity ≤ k) (b : Num) :
    Runs f d 1 (o+2) i₁ (leftCtx d o i₁ b C Γ) (leftBranch C d h ha b).erase := by
  have sub : Inputs (n+2) m k (o+2) Signed.Term.var (leftCtx d o i₁ b C Γ) := by
    cases d <;> exact (((((h.shift.shift.cons _).cons _).cons _).cons _).cons _)
  cases d with
  | false =>
    exact child.read (by decide) (by omega) sub ha (by omega)
      (tail (List.mem_cons_self ..)) (List.mem_cons_self ..)
  | true =>
    exact child.give (by decide) (by omega) sub ha (by omega)
      (tail (tail (List.mem_cons_self ..))) (List.mem_cons_self ..)

theorem Both.right (child : Both f i₂) (d : Bool) (C : F) (h : Inputs n m k o Signed.Term.var Γ)
    (a : Num) (hb : i₂.arity ≤ k) :
    Runs f d 0 (o+2) i₂ (rightCtx d o a i₂ C Γ) (rightBranch C d h a hb).erase := by
  have sub : Inputs (n+2) m k (o+2) Signed.Term.var (rightCtx d o a i₂ C Γ) := by
    cases d with
    | false => exact ((((h.shift.shift.cons _).cons _).cons _).cons _)
    | true => exact ((((((h.shift.shift.cons _).cons _).cons _).cons _).cons _).cons _)
  cases d with
  | false =>
    exact child.read (by decide) (by omega) sub hb (by omega)
      (tail (List.mem_cons_self ..)) (List.mem_cons_self ..)
  | true =>
    exact child.give (by decide) (by omega) sub hb (by omega)
      (List.mem_cons_of_mem _ (tail (List.mem_cons_self ..))) (List.mem_cons_self ..)

structure Children (e : Engine) : Prop where
  left : ∀ op p, p ≤ 1 → ∀ d, Subterm e.left true d p op
  right : ∀ op p, p ≤ 1 → ∀ d, Subterm e.right false d p op

theorem install (b : Term 3) : ∃ e : Engine, Sound e ∧ Children e ∧ e.binary = b := by
  obtain ⟨l,x⟩ := subterm true
  obtain ⟨r,y⟩ := subterm false
  obtain ⟨e,s,rfl,rfl,rfl⟩ := engine l r b
  exact ⟨e,s,⟨x,y⟩,rfl⟩

def mergeInput (op : Op) (p : Nat) (d : Bool) (h : Inputs n m k o Signed.Term.var Γ)
    (ha : i₁.arity ≤ k) (hb : i₂.arity ≤ k) :=
  let C := op.rel.test 1 0 (p+2)
  three (input d o p (op.result i₁ i₂) Γ)
    (program (addr (leftBranch C d h ha i₂).erase (leftCtx d o i₁ i₂ C Γ)))
    (program (addr (rightBranch C d h i₁ hb).erase (rightCtx d o i₁ i₂ C Γ)))

theorem Children.run (c : Children e) (op : Op) (h : Inputs n m k o Signed.Term.var Γ)
    (ha : i₁.arity ≤ k) (hb : i₂.arity ≤ k) (hp : p ≤ 1)
    (l : Both e.rules i₁) (r : Both e.rules i₂)
    (merge : eval (mergeInput op p d h ha hb) e.binary = program (addr u Γ)) :
    Runs e.rules d p o (op.result i₁ i₂) Γ u := by
  let C := op.rel.test 1 0 (p+2)
  let s := input d o p (op.result i₁ i₂) Γ
  have bound : pair i₁.code i₂.code < (op.result i₁ i₂).code := by
    cases op with
    | plus => exact small 3 _
    | times => exact small 4 _
  have deg : call e.rules.degree s = 2 := by
    cases op with
    | plus => exact e.degree3 d o p Γ
    | times => exact e.degree4 d o p Γ
  refine Traversal.Rules.binary
    (a := program (addr (leftBranch C d h ha i₂).erase (leftCtx d o i₁ i₂ C Γ)))
    (b := program (addr (rightBranch C d h i₁ hb).erase (rightCtx d o i₁ i₂ C Γ)))
    deg (Nat.lt_of_le_of_lt (left_le_pair _ _) bound)
    (Nat.lt_of_le_of_lt (right_le_pair _ _) bound) ?_ ?_ ?_
  · have next : call e.rules.left s = eval (single s) e.left := by
      cases op with
      | plus => exact e.left3 d o p Γ
      | times => exact e.left4 d o p Γ
    rw [next]
    unfold s
    rw [c.left op p hp d]
    exact l.left d C h ha i₂
  · change e.rules.Complete _ (eval (single s) e.right) _
    unfold s
    rw [c.right op p hp d]
    exact r.right d C h i₁ hb
  · cases op with
    | plus => rw [Op.result,e.merge3]; exact merge
    | times => rw [Op.result,e.merge4]; exact merge

end TermCode
end TimeTravelZF.Arithmetic.Certificate.Varying