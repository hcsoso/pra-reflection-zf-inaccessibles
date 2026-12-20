import TimeTravelZF.CertificateVaryingTemplate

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
set_option maxHeartbeats 42000

variable (env : I → Fin n → Nat) (a b : I → Nat)


macro "trace_cast" : tactic =>
  `(tactic| (
    intro j
    simp only [Der.cancel,inst,Aux.Trace.entry,imp,all,F.iff,Aux.Trace.either,alternative,rename,
          Aux.Trace.Relation.renameTest,Aux.Trace.Op.renSucc,renBase,renAdvance,renStep,renSteps,renStart,renGraph,
          renameTotal,renameUnique,renameBelongs,renameSameAt,ZF.push_zero,ZF.push_succ,
          ZF.up_zero,ZF.up_succ,id_eq]))


theorem Relation.move (x y c d e f i k : Nat) (h : Context env G) (R : Aux.Trace.Relation)
    (hx : ∀ j, x < a j) (hy : ∀ j, y < a j) (hc : ∀ j, c < a j)
    (hd : ∀ j, d < a j) (he : ∀ j, e < a j) (hf : ∀ j, f < a j)
    (eq : ∀ j, sameAt i k ∈ G j)
    (l : ∀ _ : I, Aux.Trace.Relation.aligned i k x d)
    (mid : ∀ _ : I, Aux.Trace.Relation.aligned i k y e)
    (r : ∀ _ : I, Aux.Trace.Relation.aligned i k c f)
    (yes : ∀ j, R.test x y c ∈ G j) (no : ∀ j, (R.test d e f).neg ∈ G j) :
    UniformTree env (fun j => (R.move (m := b j) (hx j) (hy j) (hc j) (hd j) (he j) (hf j)
      (eq j) (l j) (mid j) (r j) (yes j) (no j)).erase) := by
  direct_tree h

theorem Op.changeValue (x u v w : Nat) (h : Context env G) (o : Aux.Trace.Op)
    (hx : ∀ j, x < a j) (hv : ∀ j, v < a j) (hw : ∀ j, w < a j) (hu : ∀ j, u < a j)
    (e : ∀ j, sameAt v w ∈ G j) (s : ∀ j, o.step x w u ∈ G j)
    (bad : ∀ j, (o.step x v u).neg ∈ G j) :
    UniformTree env (fun j => (Aux.Trace.Op.changeValue (o := o) (m := b j)
      (hx j) (hv j) (hw j) (hu j) (e j) (s j) (bad j)).erase) := by
  cases o <;> direct_tree h
  all_goals trace_cast

theorem terminal (f y u w : Nat) (h : Context env G)
    (hy : ∀ j, y < a j) (hu : ∀ j, u < a j) (hw : ∀ j, w < a j)
    (graph : ∀ j, Aux.Trace.graph f y ∈ G j) (l : ∀ j, Aux.Trace.entry f y u ∈ G j)
    (r : ∀ j, Aux.Trace.entry f y w ∈ G j) (bad : ∀ j, (sameAt u w).neg ∈ G j) :
    UniformTree env (fun j => (Aux.Trace.terminal (m := b j) (hy j) (hu j) (hw j)
      (graph j) (l j) (r j) (bad j)).erase) := by
  direct_tree h
  all_goals trace_cast

theorem newEntry (g f p y z : Nat) (h : Context env G)
    (hg : ∀ j, g < a j) (hp : ∀ j, p < a j) (u : ∀ j, added g f p ∈ G j)
    (v : ∀ j, Aux.Trace.Relation.ordered.test y z p ∈ G j)
    (bad : ∀ j, (Aux.Trace.entry g y z).neg ∈ G j) :
    UniformTree env (fun j => (Aux.Trace.newEntry (m := b j) (hg j) (hp j)
      (u j) (v j) (bad j)).erase) := by
  direct_tree h
  all_goals trace_cast

theorem Run.boundary (f g p r y z x w i v : Nat) (h : Context env G) (o : Aux.Trace.Op)
    (run : ∀ j, Aux.Trace.Run (a j) (G j) o f g p r y z x w)
    (hi : ∀ j, i < a j) (hv : ∀ j, v < a j) (eq : ∀ j, sameAt i r ∈ G j)
    (pos : ∀ j, Aux.Trace.entry f i v ∈ G j) (bad : ∀ j, (o.advance g x i v).neg ∈ G j) :
    UniformTree env (fun j =>
      ((run j).boundary (m := b j) (hi j) (hv j) (eq j) (pos j) (bad j)).erase) := by
  direct_tree h
  all_goals trace_cast


end TraceRules.Trace
end TimeTravelZF.Arithmetic.Certificate.Varying