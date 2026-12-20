import TimeTravelZF.CertificateVaryingConstruct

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
set_option maxHeartbeats 240000

variable (env : I → Fin n → Nat) (a b : I → Nat)

private theorem singletonLaw (i : Nat) :
    exactMembers (Aux.test 0 (ZF.ObjectTranslation.atom ZF.Bisimulation.same 0 (i+2))) =
      Aux.Singleton.law 0 1 (i+2) := by
  change all ((mem 0 1).iff ((conj (mem 0 1) (sameAt 0 (i+2))).rename (ZF.up Nat.succ))) = _
  rw [rename, renameSameAt]
  rfl

theorem _root_.TimeTravelZF.Arithmetic.Certificate.Varying.TraceRules.Singleton.noSelf
    (x : Nat) (h : Context env G) (hx : ∀ j, x < a j) (yes : ∀ j, belongsAt x x ∈ G j) :
    UniformTree env (fun j => (Aux.Singleton.noSelf (m := b j) (hx j) (yes j)).erase) := by
  replay_tree h
  all_goals intro j; simp only [singletonLaw]

private theorem shiftZero : nextVar 0 = .var 1 := rfl
private theorem openZero (σ : Nat → Num) : under σ 0 = .var 0 := rfl
private theorem openOne (u : Num) :
    under (ZF.push u Signed.Term.var) 1 = subTerm nextVar u := rfl

theorem _root_.TimeTravelZF.Arithmetic.Certificate.Varying.TraceRules.Rows.Test.onRepresentatives
    (x y : Nat) (h : Context env G) (t : Numbers env T) (s : Numbers env S) (c : Aux.Rows.Test)
    (ht : ∀ j, width (T j) ≤ b j) (hs : ∀ j, width (S j) ≤ b j)
    (hx : ∀ j, x < a j) (hy : ∀ j, y < a j)
    (l : ∀ j, represents (T j) x ∈ G j) (r : ∀ j, represents (S j) y ∈ G j)
    (bad : ∀ j, ((c.objTest x y).iff (c.numTest (T j) (S j))).neg ∈ G j) :
    UniformTree env (fun j => (c.onRepresentatives (ht j) (hs j)
      (hx j) (hy j) (l j) (r j) (bad j)).erase) := by
  cases c <;> replay_tree h
  all_goals first
    | trace_rows t,s
    | try simp only [Aux.Compare.fails,Aux.Compare.apart,shiftZero,openZero,openOne,Aux.Rows.Test.numTest,instN,substFailure,substN,reopenTerm,subTerm,
        ZF.push_zero,inst,rename,renameSameAt,ZF.push_succ,ZF.up_zero,ZF.up_succ,id_eq]
      trace_rows t,s


end TraceRules.Trace
end TimeTravelZF.Arithmetic.Certificate.Varying