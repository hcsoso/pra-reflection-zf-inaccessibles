import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealFullApply
import TimeTravelZF.TripAgreementProofTreeDepthLedgerDynamicWitness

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

namespace DynamicRows
open Cert.Retype (atPosition original)
variable {op : Program 2} {arg : Term n}

open Seal
variable {tape : Term n}

/-- The certificate reconstructed from an instance must satisfy all
checks at once, in the environment extended by the supplied handle. -/
structure Body (Δ : List (Formula n)) (labels tape N p s log w f x c : Term n) where
  proof : Proof Δ (ProofTree.valid N p s log w f x c)
  safe : Proof Δ (Inspect.ok s c)
  arithmetic : Proof Δ (Deep.ok c)
  book : Proof Δ (TreeCheck.ok labels s c)
  physical : Proof Δ (Physical.ok s c)
  stamp : Proof Δ (Seal.Tree.ok labels tape (size tape) s c)
  geometry : Proof Δ (Geometry.ok labels s c)

def receive (old : Running Δ driver gate p i g s (unaryCell 7 (pair f b) ctx l) ctx pc w xs
      log stack trees ann refs ms cs)
    (clr : Proof Δ (Clear.archive log))
    (check : Proof Δ (Full.active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (inside : Proof Δ (inRange (Env.obj w) b))
    (denied : Proof Δ (mem ctx (neg (tagTerm 10 f))))
    (body : Body Δ labels tape ((source driver).budget p) p s log
      (Env.extended false w (.binary objectAt w b)) f (Exit.get ctx xs (Exit.premise l)) c)
    (step : ∀ {F : Formula n}, Full.Next (F :: Δ) driver gate p i R)
    (special : ∀ {F : Formula n}, Full.Handler (F :: Δ) driver gate p i R) : Proof Δ R := by
  have e := (Env.objectEq (Δ := Δ) w b).symmEq
  have self := Occurrence.transport e e (Rows.recovered old.live inside)
  have send := Context.useExact (packObject .zero .zero self body.proof)
  have path := Store.route (Proof.conjLeft old.sites) old.data denied
  have back := Store.land old.data denied path
    (Cert.Vault.Special.instanceAt old.run.site.sync path.sel path.ret path.jump)
    (Store.invoke old.data denied send)
  exact Full.dispatch clr (old.arrive denied back)
    (Full.applyAt check old.data denied send (Inspect.object body.safe)
      (Deep.object body.arithmetic) (TreeCheck.object body.book) (Physical.object body.physical)
      (Seal.Tree.object body.stamp) (Geometry.object body.geometry)) step special

def instantiate (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (width : Proof Δ (WidthScan.valid x (size (Env.obj w))))
    (clr : Proof Δ (Clear.archive log))
    (check : Proof Δ (Full.active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (en : Proof Δ (enabled Inst.rule Replace.scanner x ctx))
    (rebuild : let f := fst (argument x)
               let b := snd (argument x)
               let z := Exit.premise (lhs x)
               Proof Δ (inRange (Env.obj w) b) → Proof Δ (mem ctx z) →
               Proof Δ (.eq z (Inst.result f b)) →
               Σ c : Term n, Body Δ labels tape ((source driver).budget p) p s log
                 (Env.extended false w (.binary objectAt w b)) f (Exit.get ctx xs z) c)
    (step : ∀ {F : Formula n}, Full.Next (F :: Δ) driver gate p i R)
    (special : ∀ {F : Formula n}, Full.Handler (F :: Δ) driver gate p i R) : Proof Δ R := by
  have info := Cert.Vault.instFacts en
  have shape := Proof.conjLeft info
  have slots := WidthScan.instanceAtPart (WidthScan.change shape (.refl _) width)
  have inside := replaceBound (.refl _) (mapOne .succ (pairFields.right _ _)) slots
  have rest := Proof.conjRight info
  have prem := Proof.conjRight rest
  obtain ⟨_,body⟩ := rebuild inside (.conjLeft prem) (.conjRight prem)
  exact receive (old.change shape) clr check inside (.conjLeft rest) body step special

end DynamicRows
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
