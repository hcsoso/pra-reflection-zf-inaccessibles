import TimeTravelZF.TripAgreementProofTreeDepthDeepLegal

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
namespace Deep
open Context (usable)
open Cert (sent)


def graphLeaf {j : Nat} (lt : j < 5) :
    Proof Δ (ok (atom w (tagTerm j f) x)) := by
  have e := (Library.Partial.Walk.start (Δ := Δ) true (tagTerm j f) (Env.nums w)).eqTrans
    (Library.Partial.Walk.atom true j lt _ _ _)
  exact leaf (by omega) (.conjIntro (Truth.change e.symmEq
    (.conjIntro (inactive (by omega)) (inactive (by omega)))) (inactive (by omega)))

def rowFact (w f : Term n) : Proof Δ (Truth.holds w (tagTerm 5 f)) := by
  have e := (Fusion.Form.start (Δ := Δ) true (tagTerm 5 f) (Env.nums w)).eqTrans
    (Fusion.Form.sourceRow _ _ _)
  exact Truth.change e.symmEq (.conjIntro (inactive (by decide)) (inactive (by decide)))

def rowLeaf : Proof Δ (ok (atom w (tagTerm 5 f) x)) :=
  leaf (by decide) (.conjIntro (rowFact _ _) (inactive (by decide)))

def witnessTree (eq : Proof Δ (.eq (lhs x) k))
    (fact : Proof Δ (Truth.holds (Env.extended true w k) f)) (child : Proof Δ (ok c)) :
    Proof Δ (ok (node (header (tagTerm 11 f) x w z) c .zero)) := by
  have e := Fusion.Form.strip (Δ := Δ) f w
  have b := (mapOne .rightCode (mapOne .pred e)).eqTrans (tailEq _ _)
  have opened := (mapTwo (Library.Partial.Walk.run false) b eq).eqTrans
    ((Fusion.Form.start false _ _).eqTrans (Fusion.Form.openAt f w k))
  exact make _ _ (.conjIntro (.conjIntro
    (Truth.change e.symmEq (.conjIntro (inactive (by decide)) (inactive (by decide))))
    (.impIntro (PRA.under _ (Truth.change opened.symmEq fact))))
    (.conjIntro (inactive (by decide)) (.conjIntro (inactive (by decide))
      (.impIntro (PRA.under _ child)))))

def roof (w a b k : Term n) : Proof Δ (ok (roofProof w a b k)) :=
  object (combine (graphLeaf (by decide)) (combine (graphLeaf (by decide)) (graphLeaf (by decide))))

def banks (w k : Term n) : Proof Δ (ok (bankProof w k)) :=
  object (graphLeaf (by decide))

def supplied (w a b m k x : Term n) : Proof Δ (ok (Bank.bodyTree w a b m k x)) :=
  object (combine (graphLeaf (by decide)) rowLeaf)

def smaller (w a b k x : Term n) : Proof Δ (ok (Row.smallerTree w a b k x)) :=
  object (combine (graphLeaf (by decide)) rowLeaf)

def readBank (w b x : Term n) : Proof Δ (ok (Row.bankTree w b x)) :=
  witnessTree (leftField 4 _ _) (rowFact _ _) rowLeaf

end Deep
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
