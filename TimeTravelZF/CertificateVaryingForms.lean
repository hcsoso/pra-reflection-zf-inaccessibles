import TimeTravelZF.CertificateVaryingInductive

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

def Forms (env : I → Fin n → Nat) (P : I → F) : Prop :=
  ∃ x : Term n, ∀ j, eval (env j) x = formulaCode (P j)
def Values (env : I → Fin n → Nat) (K : I → Nat) : Prop :=
  ∃ x : Term n, ∀ j, eval (env j) x = K j

theorem Values.next (h : Values env K) : Values env (fun j => K j + 1) := by
  obtain ⟨x,e⟩ := h
  exact ⟨.unary .succ x,fun j => (Traversal.succValue _ _).trans (congrArg Nat.succ (e j))⟩
theorem Values.member (h : Values env K) :
    Forms env (fun j => belongsAt 0 (K j+1)) := by
  obtain ⟨x,e⟩ := h
  exact ⟨BinderCode.member x,fun j => memberEq (e j)⟩
theorem Values.memberOne (h : Values env K) :
    Forms env (fun j => belongsAt 1 (K j+2)) := by
  obtain ⟨x,e⟩ := h
  refine ⟨renameAt (fixed (belongsAt 1 2)) (.numeral 2) x,fun j => ?_⟩
  rw [renameEq (fixedEq _ _) (numeralEval _ _) (e j),renameBelongs]
  have a : RenameCode.index 2 (K j) 2 = K j+2 := by simp [RenameCode.index,Nat.add_comm]
  rw [a]; rfl
theorem Values.inductiveSet (h : Values env K) :
    Forms env (fun j => Rows.inductiveSet (K j+1)) := by
  obtain ⟨x,e⟩ := h
  exact ⟨inductivePart x,fun j => inductivePartEq (e j)⟩

namespace Forms
theorem const (C : F) : Forms env (fun _ => C) := ⟨fixed C,fun _ => fixedEq _ _⟩
theorem add (p : Forms env P) (g : Context env G) : Context env (fun j => P j :: G j) := by
  obtain ⟨x,e⟩ := p
  obtain ⟨y,d⟩ := g
  exact ⟨cons x y,fun j => extend (e j) (d j)⟩
theorem neg (p : Forms env P) : Forms env (fun j => (P j).neg) := by
  obtain ⟨x,e⟩ := p
  exact ⟨deny x,fun j => denyEq (e j)⟩
theorem and (p : Forms env P) (q : Forms env Q) :
    Forms env (fun j => (P j).conj (Q j)) := by
  obtain ⟨x,e⟩ := p
  obtain ⟨y,d⟩ := q
  exact ⟨BinderCode.conj x y,fun j => conjEq (e j) (d j)⟩
theorem imp (p : Forms env P) (q : Forms env Q) :
    Forms env (fun j => (P j).imp (Q j)) := (p.and q.neg).neg
theorem ex (p : Forms env P) : Forms env (fun j => (P j).ex) := by
  obtain ⟨x,e⟩ := p
  exact ⟨exTerm x,fun j => exEq (e j)⟩
theorem all (p : Forms env P) : Forms env (fun j => (P j).all) := p.neg.ex.neg

theorem unpack (p : Forms env P) (q : Forms env Q) (u : UniformTree env U) :
    UniformTree env (fun j => .unpack (P j) (Q j) (U j)) := by
  intro G g
  obtain ⟨l,a⟩ := u (p.add (q.add g))
  obtain ⟨x,e⟩ := p
  obtain ⟨y,d⟩ := q
  obtain ⟨z,c⟩ := g
  exact ⟨AddressCode.unpack x y z l,fun j => unpackEq (e j) (d j) (c j) (a j)⟩
theorem split (p : Forms env P) (q : Forms env Q) (u : UniformTree env U) (v : UniformTree env V) :
    UniformTree env (fun j => .split (P j) (Q j) (U j) (V j)) := by
  intro G g
  obtain ⟨l,a⟩ := u (p.neg.add g)
  obtain ⟨r,b⟩ := v (q.neg.add g)
  obtain ⟨x,e⟩ := p
  obtain ⟨y,d⟩ := q
  obtain ⟨z,c⟩ := g
  exact ⟨fork x y z l r,fun j => forkEq (e j) (d j) (c j) (a j) (b j)⟩
theorem doubleNeg (p : Forms env P) (u : UniformTree env U) :
    UniformTree env (fun j => .doubleNeg (P j) (U j)) := by
  intro G g
  obtain ⟨l,a⟩ := u (p.add g)
  obtain ⟨x,e⟩ := p
  obtain ⟨z,c⟩ := g
  exact ⟨one 5 (quoted x) z l,fun j => oneEq 5 (quotedValue (e j)) (c j) (a j)⟩
theorem clash (p : Forms env P) : UniformTree env (fun j => .clash (P j)) := by
  intro G g
  obtain ⟨x,e⟩ := p
  obtain ⟨z,c⟩ := g
  exact ⟨cell 0 (label 0 (quoted x)) z AddressCode.nil AddressCode.nil,fun j =>
    cellEq 0 (labelEq 0 (quotedValue (e j))) (c j) (numeralEval _ _) (numeralEval _ _)⟩
theorem instanceAt (p : Forms env P) (i : Nat)
    (q : Forms env (fun j => (P j).inst i)) (u : UniformTree env U) :
    UniformTree env (fun j => .instanceAt (P j) i (U j)) := by
  intro G g
  obtain ⟨l,a⟩ := u (q.neg.add g)
  obtain ⟨x,e⟩ := p
  obtain ⟨z,c⟩ := g
  exact ⟨one 7 (AddressCode.pair (quoted x) (.numeral (program (Source.Quote.lit i)))) z l,
    fun j => oneEq 7 (pairEq (quotedValue (e j)) (numeralEval _ _)) (c j) (a j)⟩
end Forms

end TimeTravelZF.Arithmetic.Certificate.Varying