import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealPlanCut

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
namespace Seal.LeftPlan
open Annotation (origin counter)
open Cert (sent)
variable {arg out tape bound e : Term n}

def applyAt (ok : Proof Δ (active labels tape N p s log stack trees ctx xs cs))
    (data : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (denied : Proof Δ (mem ctx (neg f)))
    (arg : Proof Δ (Context.usable N p s log w f x c))
    (safe : Proof Δ (Inspect.ok s c)) (arith : Proof Δ (Deep.ok c))
    (seen : Proof Δ (TreeCheck.ok labels s c)) (phys : Proof Δ (Physical.ok s c))
    (sealedOk : Proof Δ (Tree.ok labels tape (size tape) s c)) :
    let t := pick ctx ann (neg f)
    let r := pick ctx refs (neg f)
    let out := Term.binary Path.Copy.applyCode (pick ctx cs (neg f)) c
    Proof Δ (completeAt labels tape N p s log stack trees t r x out) := by
  have base := Proof.conjLeft ok
  have J := Proof.conjLeft base
  have B := Proof.conjRight base
  have extra := Proof.conjRight ok
  have guard := Proof.conjLeft (Joint.guard J)
  have book := Joint.book J
  have pages₀ := Proof.conjRight extra
  have call := Track.fromPending (selectedCall (Proof.conjRight (Proof.conjLeft data)) denied)
  have next := Joint.invoke J data denied arg safe arith seen
  have geom := Physical.State.invoke (.conjLeft B) data guard (Ledger.State.boards book) denied arg phys
  have seals := Seal.State.invoke (.conjLeft extra) book data guard denied arg seen sealedOk
  exact .conjIntro (.conjIntro (SetLog.selected data denied) (.conjIntro (.conjRight B)
    (.conjIntro next (.conjIntro geom (SetLog.trip _ _ _ _ _ _ (.conjRight B))))))
    (.conjIntro seals (Pages.resume pages₀ (.conjLeft (.conjLeft call))))

def dispatch (old : Arrival Δ driver gate p i g s log stack trees ctx ann refs cs f a c)
    (ok : let t := pick ctx ann (neg f)
          let r := pick ctx refs (neg f)
          let out := Term.binary Path.Copy.applyCode (pick ctx cs (neg f)) c
          Proof Δ (completeAt labels tape ((source driver).budget p) p s log stack trees t r a out))
    (step : ∀ {F : Formula n}, Next (F :: Δ) driver gate p i R)
    (special : ∀ {F : Formula n}, Handler (F :: Δ) driver gate p i R) : Proof Δ R := by
  let l := Annotation.left (pick ctx ann (neg f))
  have check := Proof.conjRight (Proof.conjRight (Proof.conjLeft ok))
  refine casesOf (P := .eq l .zero) (Q := nonzeroTerm l) (.impIntro (branchAssumption _)) ?_
    (step (labels := labels) (tape := tape) old.ordinary (PRA.under _ (.conjIntro check (.conjRight ok))))
  exact special ⟨liftLanding _ old.back,assumeEq,
    .impElim (PRA.under _ (.conjLeft old.back.site)) assumeEq,
    PRA.under _ old.sites,PRA.under _ old.past⟩ (PRA.under _ ok)

def clash (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (ok : Proof Δ (active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (A : F) (h : Reach (startAt idx) path ⟨.clash A,o,m,Γ⟩)
    (valid : (Aux.Tree.clash A).check o m Γ = true)
    (addr : Proof Δ (.eq x (Library.address (idx,path))))
    (step : ∀ {F : Formula n}, Next (F :: Δ) driver gate p i R)
    (special : ∀ {F : Formula n}, Handler (F :: Δ) driver gate p i R) : Proof Δ R := by
  have ret := Running.quotedClash A h valid addr old
  simp only [Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at valid
  have eq := addr.eqTrans (exactAddress h)
  have same := ((ctxMap eq).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjLeft old.code)
  have ea := Encode.ident (Δ := Δ) (form A)
  have denied := memberBridge (presentAt same valid.2 (Encode.tag 8 ea))
  have hit := memberBridge (presentAt same valid.1 ea)
  have base := Proof.conjLeft ok
  have J := Proof.conjLeft base
  exact dispatch ret (applyAt ok old.data denied (Context.select (Store.current old.data) hit)
    (Inspect.select (.conjRight (Joint.guard J)) hit)
    (Deep.select (.conjRight (Joint.sound J)) hit)
    (TreeCheck.select (Ledger.State.active (Joint.book J)) hit)
    (Physical.select (Physical.State.active (.conjLeft (.conjRight base))) hit)
    (Tree.select (Seal.State.active (.conjLeft (.conjRight ok))) hit)) step special

end Seal.LeftPlan
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
