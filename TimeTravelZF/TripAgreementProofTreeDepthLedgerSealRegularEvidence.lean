import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealRegularInstall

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

namespace Seal.Regular
open TriggerDraw

open Track.Batch (noteAt refAt)
variable {tape m ann₀ refs₀ ms₀ cs₀ : Term n}

structure Evidence (Δ : List (Formula n)) (labels tape s y a m : Term n) where
  safe : Proof Δ (Atomic.safe s (joinCode 1 .one .zero) m)
  fact : Proof Δ (Member.valid labels s y a m)
  edge : Proof Δ (boundedEdge s y a)
  trace : Proof Δ (requiredAt labels tape (size tape) s y a m)
  needed : Proof Δ (Geometry.needed labels s y a m)

def Evidence.move (e : Evidence Δ labels tape s y a m) (src : Proof Δ (.eq y i)) (dst : Proof Δ (.eq a j)) :
    Evidence Δ labels tape s i j m :=
  ⟨e.safe,Facts.changeMember src dst e.fact,shiftEdge src dst e.edge,
    Graph.move src dst e.trace,Geometry.change src dst (.refl _) e.needed⟩

def Evidence.build (N p log : Term n) (e : Evidence Δ labels tape s (Facts.pt w i) (Facts.pt w j) m) :
    Entry Δ labels tape N p s log w (joinCode 1 i j) m (Depth.atom w (joinCode 1 i j) m) := by
  have safe : Proof Δ (Atomic.safe s (joinCode 1 i j) m) :=
    Atomic.transfer ⟨.refl _,fun h => h,fun h => h⟩ ((headEq _ _).eqTrans (headEq _ _).symmEq) e.safe
  exact ⟨.conjIntro (.conjIntro (Depth.plain (by decide)) (.conjIntro (Inspect.leaf (by decide) safe)
    (.conjIntro (Deep.graphLeaf (by decide)) (TreeCheck.leaf (by decide)
      (memberEntry (.conjLeft (.conjRight e.edge)) e.fact)))))
    (Physical.leaf (by decide) (Physical.membership e.edge)),Graph.emit e.trace,Full.emit e.needed⟩

def Entry.rename (h : Entry Δ labels tape N p s log w f x c) (eq : Proof Δ (.eq f z)) :
    Entry Δ labels tape N p s log w z x c :=
  ⟨.conjIntro (.conjIntro (ProofTree.relabel (.refl _) eq (.refl _) (.conjLeft (.conjLeft h.proof)))
    (.conjRight (.conjLeft h.proof))) (.conjRight h.proof),h.record,h.geometry⟩

def memberCode : Proof Δ (.eq memberFormula (joinCode 1 .one .zero)) :=
  Encode.tag 1 (Encode.join (numeralEquation Encode.args 1) Encode.zero)

def memberTree (a y m : Term n) := Depth.atom (frame a y) (joinCode 1 .one .zero) m

def Evidence.saved (N p log : Term n) (e : Evidence Δ labels tape s y a m) :
    Entry Δ labels tape N p s log (frame a y) memberFormula m (memberTree a y m) := by
  have reps := Proof.conjLeft (Env.unpack (Proof.refl (Δ := Δ) (frame a y)))
  have left := (Env.readMap reps .one).eqTrans ((Env.next _ _ .zero).eqTrans (Env.first _ _))
  have right := (Env.readMap reps .zero).eqTrans (Env.first _ _)
  exact Entry.rename (Evidence.build N p log (e.move left.symmEq right.symmEq)) memberCode.symmEq

def Evidence.body (N p log : Term n) (e : Evidence Δ labels tape s y (Facts.pt w a) m) :
    let v := Env.extended false w y
    let f := joinCode 1 .zero (plus a .one)
    Entry Δ labels tape N p s log v f m (Depth.atom v f m) := by
  have reps := Proof.conjLeft (Env.extendEq (Δ := Δ) false w y)
  have left := (Env.readMap reps .zero).eqTrans (Env.first _ _)
  have succ := (addSucc (Δ := Δ) a .zero).eqTrans (mapOne .succ (addZero _))
  have right := (mapTwo getDefault reps succ).eqTrans (Env.next _ _ _)
  exact Evidence.build N p log (e.move left.symmEq right.symmEq)

end Seal.Regular
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
