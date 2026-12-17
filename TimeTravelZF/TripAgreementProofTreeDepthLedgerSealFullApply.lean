import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealFullCut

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

def applyAt (ok : Proof Δ (active labels tape N p s log stack trees ctx xs cs))
    (data : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (denied : Proof Δ (mem ctx (neg f)))
    (arg : Proof Δ (Context.usable N p s log w f x c))
    (safe : Proof Δ (Inspect.ok s c)) (arith : Proof Δ (Deep.ok c))
    (seen : Proof Δ (TreeCheck.ok labels s c)) (phys : Proof Δ (Physical.ok s c))
    (sealedOk : Proof Δ (Tree.ok labels tape (size tape) s c))
    (geo : Proof Δ (Geometry.ok labels s c)) :
    let t := pick ctx ann (neg f)
    let r := pick ctx refs (neg f)
    let out := Term.binary Path.Copy.applyCode (pick ctx cs (neg f)) c
    Proof Δ (completeAt labels tape N p s log stack trees t r x out) := by
  have J := Proof.conjLeft (Proof.conjLeft (Proof.conjLeft ok))
  exact .conjIntro (LeftPlan.applyAt (.conjLeft ok) data denied arg safe arith seen phys sealedOk)
    (.conjIntro (liveAt data denied) (.conjIntro (returnTape ok) (Geometry.State.invoke (.conjRight (.conjRight ok)) (Joint.book J) data (.conjLeft (Joint.guard J))
      denied arg seen safe geo)))

def dispatch (clr : Proof Δ (Clear.archive log)) (old : Arrival Δ driver gate p i g s log stack trees ctx ann refs cs f a c)
    (ok : let t := pick ctx ann (neg f)
          let r := pick ctx refs (neg f)
          let out := Term.binary Path.Copy.applyCode (pick ctx cs (neg f)) c
          Proof Δ (completeAt labels tape ((source driver).budget p) p s log stack trees t r a out))
    (step : ∀ {F : Formula n}, Next (F :: Δ) driver gate p i R)
    (special : ∀ {F : Formula n}, Handler (F :: Δ) driver gate p i R) : Proof Δ R := by
  let l := Annotation.left (pick ctx ann (neg f))
  have check := Proof.conjRight (Proof.conjRight (Proof.conjLeft (Proof.conjLeft ok)))
  have pointer := Proof.conjLeft (Proof.conjLeft (Proof.conjLeft ok))
  refine casesOf (P := .eq l .zero) (Q := nonzeroTerm l) (.impIntro (branchAssumption _)) ?_
    (step (labels := labels) (tape := tape) old.ordinary
      (Clear.fetch _ (PRA.under _ clr) (PRA.under _ pointer) (branchAssumption _))
      (PRA.under _ (.conjIntro (.conjIntro check (.conjRight (.conjLeft ok))) (.conjRight (.conjRight ok)))))
  exact special ⟨liftLanding _ old.back,assumeEq,
    .impElim (PRA.under _ (.conjLeft old.back.site)) assumeEq,
    PRA.under _ old.sites,PRA.under _ old.past⟩ (PRA.under _ clr) (PRA.under _ ok)

def clash (clr : Proof Δ (Clear.archive log)) (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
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
  have base := Proof.conjLeft (Proof.conjLeft ok)
  have J := Proof.conjLeft base
  exact dispatch clr ret (applyAt ok old.data denied (Context.select (Store.current old.data) hit)
    (Inspect.select (.conjRight (Joint.guard J)) hit)
    (Deep.select (.conjRight (Joint.sound J)) hit)
    (TreeCheck.select (Ledger.State.active (Joint.book J)) hit)
    (Physical.select (Physical.State.active (.conjLeft (.conjRight base))) hit)
    (Tree.select (Seal.State.active (.conjLeft (.conjRight (.conjLeft ok)))) hit)
    (Geometry.select (Geometry.State.active (.conjRight (.conjRight ok))) hit)) step special

end Seal.Full
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
