import TimeTravelZF.CertificateVaryingGrowth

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

namespace TraceRules.Trace
variable {p o : Nat} {q : Num}

open Aux.Trace
variable {op : Op} {i₁ i₂ : Num} {T S : I → Num}

variable {W : I → Tree}

open Aux.Trace.Op
variable {X Y : Nat}
set_option maxHeartbeats 65000

variable (env : I → Fin n → Nat) (a b : I → Nat)

private theorem lawAt (f p : Nat) :
    exactMembers (Aux.test 0 (ZF.Formula.disj (.mem 0 (f+2))
      (ZF.ObjectTranslation.atom ZF.Bisimulation.same 0 (p+2)))) =
      Aux.Trace.Adjunction.law 0 1 (f+2) (p+2) := by
  change all ((mem 0 1).iff ((conj (mem 0 1) (Aux.Trace.either (mem 0 (f+2))
    (sameAt 0 (p+2)))).rename (ZF.up Nat.succ))) = _
  simp only [Aux.Trace.either, rename, renameSameAt]
  rfl
/-- The proof of pairing is independent of the surrounding numerical widths. -/
theorem _root_.TimeTravelZF.Arithmetic.Certificate.Varying.TraceRules.Interpreted.pairing
    (h : Context env G) (bad : ∀ j, (F.embed (ZF.Bisimulation.templates.translate ZF.pairing)).neg ∈ G j) :
    UniformTree env (fun j => (Aux.Interpreted.pairing (n := a j) (m := b j) (bad j)).erase) := by
  replay_tree h

theorem orderedExists (x y : Nat) (h : Context env G)
    (hx : ∀ j, x < a j) (hy : ∀ j, y < a j)
    (bad : ∀ j, (ex (Aux.Trace.Relation.ordered.test (x+1) (y+1) 0)).neg ∈ G j) :
    UniformTree env (fun j => (Aux.Trace.orderedExists (m := b j)
      (hx j) (hy j) (bad j)).erase) := by
  replay_tree h

theorem Adjunction.existsAdded (f p : Nat) (h : Context env G)
    (hf : ∀ j, f < a j) (hp : ∀ j, p < a j)
    (bad : ∀ j, (ex (added 0 (f+1) (p+1))).neg ∈ G j) :
    UniformTree env (fun j => (Aux.Trace.Adjunction.existsAdded (m := b j)
      (hf j) (hp j) (bad j)).erase) := by
  replay_tree h
  all_goals intro j; simp only [lawAt]

end TraceRules.Trace
end TimeTravelZF.Arithmetic.Certificate.Varying