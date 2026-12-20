import TimeTravelZF.CertificateVaryingCompare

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

theorem Op.extractAddition (x y z : Nat) (t : Numbers env T) (s : Numbers env S) (h : Context env G)
    (hp : ∀ j, width (T j) ≤ b j) (hi : ∀ j, width (S j) ≤ b j)
    (hx : ∀ j, x < a j) (hy : ∀ j, y < a j) (hz : ∀ j, z < a j)
    (u : ∀ j, represents (T j) x ∈ G j) (v : ∀ j, represents (S j) y ∈ G j)
    (w : ∀ j, plus.rel.test x y z ∈ G j)
    (bad : ∀ j, (represents (plus.result (T j) (S j)) z).neg ∈ G j) :
    UniformTree env (fun j => (Aux.Trace.Op.extractAddition (hp j) (hi j) (hx j) (hy j) (hz j)
      (u j) (v j) (w j) (bad j)).erase) := by
  replay_tree h
  all_goals first
    | trace_rows t,s
    | try simp only [leastNumber,F.liftN,instN,substN,subShortfall,substFailure,under_shift,reopenTerm,subTerm,
            ZF.push_zero,inst,rename,renameSameAt,renameRep,Aux.Trace.Relation.renameTest,
            ZF.push_succ,ZF.up_zero,ZF.up_succ,id_eq]
      try simp only [shortfall,premises,within,Aux.Trace.either,located]
      trace_rows t,s

theorem Op.extractMultiplication (x y z : Nat) (t : Numbers env T) (s : Numbers env S) (h : Context env G)
    (hp : ∀ j, width (T j) ≤ b j) (hi : ∀ j, width (S j) ≤ b j)
    (hx : ∀ j, x < a j) (hy : ∀ j, y < a j) (hz : ∀ j, z < a j)
    (u : ∀ j, represents (T j) x ∈ G j) (v : ∀ j, represents (S j) y ∈ G j)
    (w : ∀ j, times.rel.test x y z ∈ G j)
    (bad : ∀ j, (represents (times.result (T j) (S j)) z).neg ∈ G j) :
    UniformTree env (fun j => (Aux.Trace.Op.extractMultiplication (hp j) (hi j) (hx j) (hy j) (hz j)
      (u j) (v j) (w j) (bad j)).erase) := by
  replay_tree h
  all_goals first
    | trace_rows t,s
    | try simp only [leastNumber,F.liftN,instN,substN,subShortfall,substFailure,under_shift,reopenTerm,subTerm,
            ZF.push_zero,inst,rename,renameSameAt,renameRep,Aux.Trace.Relation.renameTest,
            ZF.push_succ,ZF.up_zero,ZF.up_succ,id_eq]
      try simp only [shortfall,premises,within,Aux.Trace.either,located]
      trace_rows t,s


end TraceRules.Trace
end TimeTravelZF.Arithmetic.Certificate.Varying