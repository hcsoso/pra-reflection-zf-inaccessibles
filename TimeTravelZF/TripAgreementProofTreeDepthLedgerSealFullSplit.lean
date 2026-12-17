import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealFullUnpack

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

namespace Seal.Full
open Annotation (origin counter)
open Cert (sent)
variable {arg out tape bound e : Term n}

def split (clr : Proof Δ (Clear.archive log)) (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (check : Proof Δ (active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (A B : F) (u v : Aux.Tree)
    (h : Reach (startAt idx) path ⟨.split A B u v,o,m,Γ⟩)
    (ok : Library.Site.Valid ⟨.split A B u v,o,m,Γ⟩)
    (addr : Proof Δ (.eq x (Library.address (idx,path))))
    (step : ∀ {F : Formula n}, Next (F :: Δ) driver gate p i R)
    (special : ∀ {F : Formula n}, Handler (F :: Δ) driver gate p i R) : Proof Δ R := by
  have ret := Running.quotedSplit A B u v h ok addr old
  simp only [Library.Site.Valid,Normal,Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at ok
  obtain ⟨⟨ma,mb,rfl,rfl⟩,⟨⟨no,_⟩,_⟩⟩ := ok
  have eq := addr.eqTrans (exactAddress h)
  have same := ((ctxMap eq).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjLeft old.code)
  have ea := Encode.ident (Δ := Δ) (form A)
  have eb := Encode.ident (Δ := Δ) (form B)
  have denied := memberBridge (presentAt same no (Encode.tag 8 (Encode.tag 9 (Encode.join ea eb))))
  have left := memberBridge (presentAt same ma ea)
  have right := memberBridge (presentAt same mb eb)
  have l := Store.lookup old.data left
  have r := Store.lookup old.data right
  have base := Proof.conjLeft (Proof.conjLeft check)
  have J := Proof.conjLeft base
  have I := Proof.conjRight (Joint.guard J)
  have D := Proof.conjRight (Joint.sound J)
  have L := Ledger.State.active (Joint.book J)
  have P := Physical.State.active (Proof.conjLeft (Proof.conjRight base))
  have S := Seal.State.active (Proof.conjLeft (Proof.conjRight (Proof.conjLeft check)))
  have H := Geometry.State.active (.conjRight (Proof.conjRight check))
  refine dispatch clr ret (applyAt check old.data denied (Reframe.join .zero l r) ?_ ?_ ?_ ?_ ?_ ?_) step special
  · exact Inspect.combine
      (Depth.Rebind.preserve (.conjLeft l) (Inspect.select I left))
      (Depth.Rebind.preserve (.conjLeft r) (Inspect.select I right))
  · exact Deep.combine
      (Deep.reframe w (.conjLeft l) (Deep.select D left))
      (Deep.reframe w (.conjLeft r) (Deep.select D right))
  · exact TreeCheck.combine
      (Ledger.Rebind.preserve (.conjLeft l) (TreeCheck.select L left))
      (Ledger.Rebind.preserve (.conjLeft r) (TreeCheck.select L right))
  · exact Physical.combine
      (ReframeCheck.physical (.conjLeft l) (Physical.select P left))
      (ReframeCheck.physical (.conjLeft r) (Physical.select P right))
  · exact Tree.combine
      (ReframeCheck.seals (.conjLeft l) (Tree.select S left))
      (ReframeCheck.seals (.conjLeft r) (Tree.select S right))
  · exact Geometry.combine
      (Geometry.rebind (.conjLeft l) (Geometry.select H left))
      (Geometry.rebind (.conjLeft r) (Geometry.select H right))

end Seal.Full
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
