import TimeTravelZF.CertificateVaryingBoundary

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
set_option maxHeartbeats 460000

variable (env : I → Fin n → Nat) (a b : I → Nat)

macro "coord_cast" : tactic =>
  `(tactic| (
    intro j
    simp only [Der.cancel,Interpreted.eitherSame,Aux.Relation.entry,inst,Aux.Trace.entry,imp,all,F.iff,Aux.Trace.either,alternative,rename,
          Aux.Trace.Relation.renameTest,Aux.Trace.Op.renSucc,renBase,renAdvance,renStep,renSteps,renStart,renGraph,
          renameTotal,renameUnique,renameBelongs,renameSameAt,ZF.push_zero,ZF.push_succ,
          ZF.up_zero,ZF.up_succ,id_eq]))


theorem identifyFirst (x y p s t u v c d : Nat) (h : Context env G)
    (l : ∀ j, Aux.Trace.Parts (a j) (G j) x y p s t)
    (r : ∀ j, Aux.Trace.Parts (a j) (G j) u v p c d)
    (bad : ∀ j, (sameAt x u).neg ∈ G j) :
    UniformTree env (fun j => (Aux.Trace.identifyFirst (m := b j) (l j) (r j) (bad j)).erase) := by
  direct_tree h
  all_goals coord_cast <;> rfl

theorem identifySecond (x y p s t u v c d : Nat) (h : Context env G)
    (l : ∀ j, Aux.Trace.Parts (a j) (G j) x y p s t)
    (r : ∀ j, Aux.Trace.Parts (a j) (G j) u v p c d)
    (bad : ∀ j, (sameAt y v).neg ∈ G j) :
    UniformTree env (fun j => (Aux.Trace.identifySecond (m := b j) (l j) (r j) (bad j)).erase) := by
  direct_tree h
  all_goals coord_cast <;> rfl

theorem classify (g f p i v y z : Nat) (h : Context env G)
    (hi : ∀ j, i < a j) (hv : ∀ j, v < a j) (hy : ∀ j, y < a j)
    (hz : ∀ j, z < a j) (hp : ∀ j, p < a j)
    (l : ∀ j, added g f p ∈ G j) (r : ∀ j, Aux.Trace.Relation.ordered.test y z p ∈ G j)
    (pos : ∀ j, Aux.Trace.entry g i v ∈ G j) (old : ∀ j, (Aux.Trace.entry f i v).neg ∈ G j)
    (bad : ∀ j, ((sameAt i y).conj (sameAt v z)).neg ∈ G j) :
    UniformTree env (fun j => (Aux.Trace.classify (m := b j) (hi j) (hv j) (hy j) (hz j) (hp j)
      (l j) (r j) (pos j) (old j) (bad j)).erase) := by
  direct_tree h
  all_goals coord_cast <;> rfl

theorem Extension.recover (f g p r y z i v : Nat) (h : Context env G)
    (ext : ∀ j, Aux.Trace.Extension (a j) (G j) f g p r y z)
    (hi : ∀ j, i < a j) (hv : ∀ j, v < a j) (pos : ∀ j, belongsAt i y ∈ G j)
    (l : ∀ j, Aux.Trace.entry g i v ∈ G j) (bad : ∀ j, (Aux.Trace.entry f i v).neg ∈ G j) :
    UniformTree env (fun j =>
      ((ext j).recover (m := b j) (hi j) (hv j) (pos j) (l j) (bad j)).erase) := by
  direct_tree h
  all_goals
    intro j
    first
    | solve | simp only [Der.cancel,List.map_cons]
    | solve | simp only [inst,imp,F.iff,rename,renameSameAt,ZF.push_zero,ZF.push_succ,id_eq]
    | rfl

end TraceRules.Trace
end TimeTravelZF.Arithmetic.Certificate.Varying