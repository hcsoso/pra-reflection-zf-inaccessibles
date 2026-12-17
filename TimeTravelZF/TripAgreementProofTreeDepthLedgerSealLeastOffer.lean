import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealLeastActive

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

namespace Minimum.Build
open Seal
variable {tape : Term n}

def drawingOK (labels tape s c : Term n) :=
  Formula.conj (Physical.ok s c)
    (.conj (Seal.Tree.ok labels tape (size tape) s c) (Geometry.ok labels s c))

def numberBody (A : F) (t : Num)
    (store : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (active : Proof Δ (Full.active labels tape N p s log stack trees ctx xs cs))
    (hit : Proof Δ (mem ctx (val (form (A.instN t))))) :
    let f := val (form (A.instN t))
    Proof Δ (drawingOK labels tape s
      (NumericLift.rebuild A (frame w (Truth.value w t)) (pick ctx xs f) (Reframe.run w (pick ctx cs f)))) := by
  let f := val (n := n) (form (A.instN t))
  have prior := Context.select (Store.current store) hit
  have src := Reframe.exactFrame prior
  have eq := (Proof.conjLeft (Env.extendEq (Δ := Δ) true w (Truth.value w t))).symmEq
  have left := Proof.conjLeft active
  have phys := ReframeCheck.physical (w := w) (Proof.conjLeft prior)
    (Physical.select (Physical.State.active (.conjLeft (.conjRight (.conjLeft left)))) hit)
  have trace := ReframeCheck.seals (w := w) (Proof.conjLeft prior)
    (Seal.Tree.select (Seal.State.active (.conjLeft (.conjRight left))) hit)
  have geo := Geometry.rebind (w := w) (Proof.conjLeft prior)
    (Geometry.select (Geometry.State.active (.conjRight (.conjRight active))) hit)
  have P := Edges.numbers (N := N) (p := p) (s := s) (log := log)
    (x := pick ctx xs f) (c := Reframe.run w (pick ctx cs f)) A (ZF.push t Signed.Term.var) Signed.Term.var eq
  have T := Marks.numbers (labels := labels) (tape := tape) (bound := size tape)
    (N := N) (p := p) (s := s) (log := log)
    (x := pick ctx xs f) (c := Reframe.run w (pick ctx cs f)) A (ZF.push t Signed.Term.var) Signed.Term.var eq
  have G := GeometrySlots.numbers (labels := labels) (N := N) (p := p) (s := s) (log := log)
    (x := pick ctx xs f) (c := Reframe.run w (pick ctx cs f)) A (ZF.push t Signed.Term.var) Signed.Term.var eq
  rw [subN_id] at P T G
  exact .conjIntro (P src phys) (.conjIntro (T src trace) (G src geo))

def offerDrawing (A : F) (w i x y cs : Term n) (old : Proof Δ (drawingOK labels tape s c)) :
    Proof Δ (drawingOK labels tape s (offerTree A w i x y c (recovered A w i y cs))) :=
  .conjIntro (Physical.number (Physical.combine (.conjLeft old)
    (Physical.leaf (by decide) (Physical.other (by decide) (by decide) (by decide)))))
    (.conjIntro (Seal.Tree.number (Seal.Tree.combine (.conjLeft (.conjRight old))
      (Seal.Tree.leaf (by decide) (inactive (j := 1) (by decide)))))
      (Geometry.number (Geometry.combine (.conjRight (.conjRight old))
        (Geometry.leaf (by decide) (Geometry.other (by decide) (by decide) (by decide))))))

end Minimum.Build
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
