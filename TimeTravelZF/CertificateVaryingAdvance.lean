import TimeTravelZF.CertificateVaryingCoordinates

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

theorem Run.advance (f g p r y z x w i v : Nat) (h : Context env G) (o : Aux.Trace.Op)
    (run : ∀ j, Aux.Trace.Run (a j) (G j) o f g p r y z x w)
    (hi : ∀ j, i < a j) (hv : ∀ j, v < a j) (pos : ∀ j, belongsAt i y ∈ G j)
    (l : ∀ j, Aux.Trace.entry g i v ∈ G j) (bad : ∀ j, (o.advance g x i v).neg ∈ G j) :
    UniformTree env (fun j =>
      ((run j).advance (m := b j) (hi j) (hv j) (pos j) (l j) (bad j)).erase) := by
  direct_tree h
  all_goals first
    | solve | coord_cast
    | solve | intro j; simp only [List.map_cons,Der.cancel]
    | intro j; rfl

theorem Extension.valid (f g p r y z : Nat) (h : Context env G)
    (ext : ∀ j, Aux.Trace.Extension (a j) (G j) f g p r y z)
    (bad : ∀ j, (Aux.Trace.graph g y).neg ∈ G j) :
    UniformTree env (fun j => ((ext j).valid (m := b j) (bad j)).erase) := by
  direct_tree h
  all_goals first
    | solve | coord_cast
    | solve | intro j; simp only [List.map_cons,Der.cancel]
    | intro j; rfl

end TraceRules.Trace
end TimeTravelZF.Arithmetic.Certificate.Varying