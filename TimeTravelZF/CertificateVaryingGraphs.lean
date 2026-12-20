import TimeTravelZF.CertificateVaryingPairs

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

theorem Initial.valid (g y z p : Nat) (h : Context env G)
    (init : ∀ j, Aux.Trace.Initial (a j) (G j) g p y z)
    (bad : ∀ j, (Aux.Trace.graph g y).neg ∈ G j) :
    UniformTree env (fun j => ((init j).valid (m := b j) (bad j)).erase) := by
  replay_tree h

theorem grow (r y z x w : Nat) (h : Context env G) (o : Aux.Trace.Op)
    (hx : ∀ j, x < a j) (hr : ∀ j, r < a j) (hw : ∀ j, w < a j)
    (hy : ∀ j, y < a j) (hz : ∀ j, z < a j)
    (old : ∀ j, o.rel.test x r w ∈ G j) (s : ∀ j, Rows.successor y r ∈ G j)
    (u : ∀ j, o.step x w z ∈ G j) (bad : ∀ j, (o.rel.test x y z).neg ∈ G j) :
    UniformTree env (fun j =>
      (Aux.Trace.grow (o := o) (m := b j) (hx j) (hr j) (hw j) (hy j) (hz j)
        (old j) (s j) (u j) (bad j)).erase) := by
  replay_tree h

theorem Op.initial (x y z : Nat) (h : Context env G) (o : Aux.Trace.Op)
    (hy : ∀ j, y < a j) (hz : ∀ j, z < a j)
    (empty : ∀ j, Rows.vacant y ∈ G j) (start : ∀ j, o.start x z ∈ G j)
    (bad : ∀ j, (o.rel.test x y z).neg ∈ G j) :
    UniformTree env (fun j => (Aux.Trace.Op.initial (o := o) (m := b j)
      (hy j) (hz j) (empty j) (start j) (bad j)).erase) := by
  replay_tree h

end TraceRules.Trace
end TimeTravelZF.Arithmetic.Certificate.Varying