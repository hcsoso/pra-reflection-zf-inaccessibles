import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealGeometryReceive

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
variable {dst : Term n}

structure Moves (s t : Term n) where
  same : ∀ {Γ : List (Formula n)} {i j : Term n}, Proof Γ (boundedSame s i j) → Proof Γ (boundedSame t i j)
  edge : ∀ {Γ : List (Formula n)} {i j : Term n}, Proof Γ (boundedEdge s i j) → Proof Γ (boundedEdge t i j)

def Moves.draw (N s x k : Term n) : Moves s (output N s x k) where
  same := fun h => drawSame _ _ _ h
  edge := fun h => Birth.stable _ _ _ h

def Moves.board (eq : ∀ {Γ : List (Formula n)}, Proof Γ (.eq (snd t) (snd s))) :
    Moves s t where
  same := fun old => transferSame (mapOne .leftCode eq)
    (mapOne .leftCode (mapOne .leftCode (mapOne .rightCode eq))) old
  edge := fun old => transferEdge (mapOne .leftCode eq)
    (mapOne .rightCode (mapOne .leftCode (mapOne .rightCode eq))) old

def Moves.viewEq (s t u : Term n) : Moves (view s u) (view t u) :=
  Moves.board ((pairFields.right _ _).eqTrans (pairFields.right _ _).symmEq)

def Moves.save (N s g t : Term n) : Moves s (view t (Exit.page N s g)) := by
  have page : Moves (Birth.roof N (Exit.start N s g)) (view t (Exit.page N s g)) :=
    Moves.board (pairFields.right _ _)
  let x := Anchor.index s g
  let k : Term n := lengthTwo .zero
  exact ⟨fun old => page.same (bornSame N .zero (runSame growLoop .zero (loopZero N (mid N s x k))
      (runSame growIns k (beginIns N s x k)
        (transferSame (prepareDots N s x k) (prepareSame N s x k) old)))),
    fun old => page.edge (bornEdge N .zero (growLoop.edges .zero (loopZero N (mid N s x k))
      (growIns.edges k (beginIns N s x k)
        (transferEdge (prepareDots N s x k) (prepareDown N s x k) old))))⟩

def Moves.thaw (s a d u v j z : Term n) : Moves (view s u) (result s a d u v j z) := by
  have eq : ∀ {Δ : List (Formula n)}, Proof Δ (.eq u (snd (view s u))) :=
    fun {_} => (pairFields.right _ _).symmEq
  have back : Moves (result s a d (snd (view s u)) v j z) (result s a d u v j z) :=
    Moves.board (mapOne .rightCode (mapTwo .pairCode (.refl _)
      (mapThree Trip.pasteBoard eq (.refl _) (.refl _))))
  exact ⟨fun h => back.same (Physical.saveSame _ _ _ _ _ _ h),
    fun h => back.edge (Physical.saveOrder _ _ _ _ _ _ h)⟩

def Moves.trace (B : Moves s dst) (h : Proof Δ (TraceOrder.valid s i x)) :
    Proof Δ (TraceOrder.valid dst i x) :=
  .conjIntro (Inputs.certify (.impIntro (Steps.give
    (B.edge (Steps.read (PRA.under _ (.conjLeft h)) assumeEq))))) (B.same (.conjRight h))

def stay (P : Stay.Prefix s dst) (B : Moves s dst) (E : Extends labels next)
    (sync : Proof Δ (Stay.synced labels s))
    (facts : Proof Δ (Facts.entry labels s w f x)) (h : Proof Δ (entry labels s w f x)) :
    Proof Δ (entry next dst w f x) := by
  let A := Formula.eq (hd f) .one
  have pos := Proof.conjLeft (Proof.impElim (PRA.under A (Proof.conjLeft (Proof.conjRight facts))) assumeEq)
  have rel := Stay.rel P pos
  have fit := nameBound (PRA.under A (.conjLeft sync)) (PRA.under A (.conjRight sync)) pos
  have eq := (Inputs.value (E (Inputs.available fit))).symmEq.eqTrans
    (mapTwo getDefault (.refl _) (Proof.conjRight rel))
  exact .conjIntro (.impIntro (Member.map (.conjLeft rel) eq
    (.impElim (PRA.under A (.conjLeft h)) assumeEq) (fun p => B.trace p)))
    (.conjIntro (.impIntro (B.edge (.impElim (PRA.under _ (.conjLeft (.conjRight h))) assumeEq)))
      (.impIntro (B.trace (.impElim (PRA.under _ (.conjRight (.conjRight h))) assumeEq))))

end Seal.Geometry
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
