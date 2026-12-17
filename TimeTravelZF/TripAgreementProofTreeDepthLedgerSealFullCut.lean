import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealFullActive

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

def cut (clr : Proof Δ (Clear.state s log)) (old : Running Δ driver gate p i g s (cutCell f ctx l r) ctx pc w xs
    log stack trees ann refs ms cs)
    (check : Proof Δ (active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (left : Proof Δ (Depth.ready l (push f ctx) w))
    (right : Proof Δ (Depth.ready r (push (neg f) ctx) w))
    (obj : Proof Δ (ObjectWalk.Joint.valid f f (Exit.dst ((source driver).budget p) s g)
      (Env.obj w) (Env.obj w))) (step : Next Δ driver gate p i R) : Proof Δ R := by
  have A := Proof.conjLeft (Proof.conjLeft check)
  have B := Proof.conjRight A
  have C := Proof.conjRight (Proof.conjLeft check)
  have J := Proof.conjLeft A
  have G := Proof.conjLeft (Joint.guard J)
  have geo := Geometry.State.cut (.conjRight (.conjRight check)) (Joint.book J) old.data G g f pc l
  refine step (old.right left right obj)
    (Clear.cut _ _ _ _ _ _ clr (Funding.enough old.run.funds.localBound))
    (.conjIntro (.conjIntro (.conjIntro (Joint.cut J old.data g f pc l)
    (.conjIntro (Physical.State.cut (.conjLeft B) old.data G g f pc l)
      (SetLog.cut g pc w xs ann refs (.conjRight B) (Depth.forget left)))) (.conjIntro
        (Seal.State.cut (.conjLeft C) (Joint.book J) old.data G g f pc l) ?_)) (.conjIntro (advanceTape _ (blankRise _ _) check) geo))
  exact LeftPlan.Pages.append (LeftPlan.Pages.plain (.conjRight C) (Anchor.index s g) (.numeral 2)) _

def quotedCut (clr : Proof Δ (Clear.state s log)) (A : F) (u v : Aux.Tree) (lt : idx < 13)
    (h : Reach (startAt idx) path ⟨.cut A u v,o,m,Γ⟩)
    (ok : (Aux.Tree.cut A u v).check o m Γ = true)
    (bound : Proof Δ (Internal.lower (size (Env.obj w)) (.numeral o)))
    (eq : Proof Δ (.eq x (Library.address (idx,path))))
    (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (check : Proof Δ (active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (step : Next Δ driver gate p i R) : Proof Δ R := by
  simp only [Aux.Tree.check,Bool.and_eq_true] at ok
  have e := eq.eqTrans (exactAddress h)
  have same := ((ctxMap e).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjLeft old.code)
  have ea := Encode.ident (Δ := Δ) (form A)
  have shape := Encode.two ea same (Encode.ident (Source.Quote.addr u (A :: Γ)))
    (Encode.ident (Source.Quote.addr v (A.neg :: Γ)))
  have curr := old.change (e.eqTrans shape)
  exact cut clr curr check
    (Depth.change (.refl _) (Encode.cons ea same) (.refl _) (atPath lt (h.append (.left .here)) bound))
    (Depth.change (.refl _) (Encode.cons (Encode.tag 8 ea) same) (.refl _)
      (atPath lt (h.append (.right .here)) bound))
    (Depth.reflexive A (of_decide_eq_true ok.1.1).1 bound (cutBindings _ g old.early)) step

def quotedKeep (clr : Proof Δ (Clear.state s log)) (H : Ctx) (u : Aux.Tree) (lt : idx < 13)
    (h : Reach (startAt idx) path ⟨.keep H u,o,m,Γ⟩)
    (ok : (Aux.Tree.keep H u).check o m Γ = true)
    (bound : Proof Δ (Internal.lower (size (Env.obj w)) (.numeral o)))
    (eq : Proof Δ (.eq x (Library.address (idx,path))))
    (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (check : Proof Δ (active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (step : Next Δ driver gate p i R) : Proof Δ R := by
  simp only [Aux.Tree.check,Bool.and_eq_true,selectable_iff] at ok
  have e := eq.eqTrans (exactAddress h)
  have same := ((ctxMap e).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjLeft old.code)
  have shape := Encode.one 1 (Encode.ident (Encode.env H)) same (Encode.ident (Source.Quote.addr u H))
  exact keep clr (old.change (e.eqTrans shape)) check (Library.Encode.subset H ok.1 same)
    (atPath lt (h.append (.keep .here)) bound) step

end Seal.Full
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
