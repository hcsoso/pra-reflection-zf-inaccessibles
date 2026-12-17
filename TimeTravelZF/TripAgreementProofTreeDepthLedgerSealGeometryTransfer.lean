import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealPlanCatalog

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}
namespace Depth
open Library
open Reindex Lowering Placement Funding
open Cert.Vault.Special
variable {ctx xs ann refs stack trees ms cs pc : Term n} {R : Formula n}
open Exit Annotation
variable {driver : Program 4} {gate : Program 1}
open Track.Batch

open Inputs (pick)
open Library.Encode Source.Quote
variable {idx o m : Nat} {path : List Bool} {Γ : Ctx}
namespace Ledger
variable {labels next flag mark : Term n}

namespace Seal.Geometry

def memberTransfer (board : Proof Δ (Color.coherent s)) (phys : Proof Δ (Floyd.physical s))
    (l : Proof Δ (agrees s i a)) (r : Proof Δ (agrees s j b)) (e : Proof Δ (.eq x y))
    (h : Proof Δ (needed labels s i j x)) : Proof Δ (needed labels s a b y) := by
  have rel := Color.agree board r
  have chain := mapTwo .nodeCode (Proof.refl (.numeral 1)) (tailEqOf (tailEqOf e))
  refine Member.map (.conjLeft rel) (mapTwo getDefault (.refl _) (.conjRight rel)) h ?_
  intro A B data
  exact TraceOrder.reindex (PRA.under A (PRA.under B chain)) (.refl _)
    (TraceOrder.transfer (PRA.under A (PRA.under B (.conjLeft phys)))
      (PRA.under A (PRA.under B (Physical.forward l))) data)

def bankTransfer (phys : Proof Δ (Floyd.physical s)) (pt : Proof Δ (agrees s i j))
    (e : Proof Δ (.eq x y)) (h : Proof Δ (boundedEdge s (Bank.top x) i)) :
    Proof Δ (boundedEdge s (Bank.top y) j) :=
  TriggerDraw.shiftEdge (headEqOf (tailEqOf (tailEqOf e))) (.refl _)
    (Floyd.replaceRight phys h (Physical.forward pt))

def rowTransfer (phys : Proof Δ (Floyd.physical s)) (pt : Proof Δ (agrees s i j))
    (e : Proof Δ (.eq x y)) (h : Proof Δ (TraceOrder.valid s i x)) :
    Proof Δ (TraceOrder.valid s j y) :=
  TraceOrder.reindex e (.refl _) (TraceOrder.transfer (.conjLeft phys) (Physical.forward pt) h)

def transfer (board : Proof Δ (Color.coherent s)) (phys : Proof Δ (Floyd.physical s))
    (cmp : Proof Δ (ObjectWalk.compare f g s (Env.obj w) (Env.obj v))) (e : Proof Δ (.eq x y))
    (h : Proof Δ (entry labels s w f x)) : Proof Δ (entry labels s v g y) := by
  have head := Proof.conjLeft (ObjectWalk.expose cmp)
  refine .conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.impIntro ?_))
  · let P := Formula.eq (hd g) .one
    have tag := (PRA.under P head).eqTrans assumeEq
    have pts := Facts.pairPoints (idx := 1) (by decide) (PRA.under P cmp) tag
    exact memberTransfer (PRA.under P board) (PRA.under P phys) (.conjLeft pts) (.conjRight pts)
      (PRA.under P e) (.impElim (PRA.under P (.conjLeft h)) tag)
  · let P := Formula.eq (hd g) (.numeral 4)
    have tag := (PRA.under P head).eqTrans assumeEq
    have pt := Facts.single (m := 4) (by decide) (by decide) (PRA.under P cmp) tag
    exact bankTransfer (PRA.under P phys) pt (PRA.under P e)
      (.impElim (PRA.under P (.conjLeft (.conjRight h))) tag)
  · let P := Formula.eq (hd g) (.numeral 5)
    have tag := (PRA.under P head).eqTrans assumeEq
    have pt := Facts.rowPoint (PRA.under P cmp) tag
    exact rowTransfer (PRA.under P phys) pt (PRA.under P e)
      (.impElim (PRA.under P (.conjRight (.conjRight h))) tag)

def join {P Q : Formula n} (p : Proof Δ (Member.needed flag mark P))
    (q : Proof Δ (Member.needed flag mark Q)) :
    Proof Δ (Member.needed flag mark (.conj P Q)) := by
  let F := Formula.eq flag .zero
  have A := Proof.impElim (PRA.under F p) assumeEq
  have B := Proof.impElim (PRA.under F q) assumeEq
  exact .impIntro (.conjIntro
    (.impIntro (.conjIntro (.impElim (PRA.under _ (.conjLeft A)) assumeEq)
      (.impElim (PRA.under _ (.conjLeft B)) assumeEq)))
    (.impIntro (.conjIntro (.impElim (PRA.under _ (.conjRight A)) assumeEq)
      (.impElim (PRA.under _ (.conjRight B)) assumeEq))))

def paste (a b u v k z : Term n) (facts : Proof Δ (Facts.membership labels s i j x))
    (h : Proof Δ (needed labels s i j x)) :
    Proof Δ (needed labels (result s a b u v k z) (plus (width u) i) (plus (width u) j)
      (.binary sendCode x (width u))) := by
  have rel := Ledger.trip a b u v k z (Proof.conjLeft facts)
  have both := join (Proof.conjRight (Proof.conjRight facts)) h
  exact Member.map (.conjLeft rel) (mapTwo getDefault (.refl _) (.conjRight rel)) both
    (fun data => .conjRight (TraceOrder.pastePayload _ _ _ _ _ _ data))

end Seal.Geometry
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
