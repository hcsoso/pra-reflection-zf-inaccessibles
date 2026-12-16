import TimeTravelZF.TripAgreementProofTreeDepthLedgerJoint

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

def Proceed (Δ : List (Formula n)) (driver : Program 4) (gate : Program 1) (p i : Term n) (R : Formula n) :=
  ∀ {labels g s x ctx pc w xs log stack trees ann refs ms cs : Term n},
    Running Δ driver gate p (.unary .succ i) g s x ctx pc w xs log stack trees ann refs ms cs →
    Proof Δ (checks labels ((source driver).budget p) p s log stack trees ctx xs cs) → Proof Δ R

def Trigger (Δ : List (Formula n)) (driver : Program 4) (gate : Program 1) (p i : Term n) (R : Formula n) :=
  ∀ {labels g s log stack trees t r arg out : Term n},
    SpecialReturn Δ driver gate p i g s log stack trees t r arg out →
    Proof Δ (checks labels ((source driver).budget p) p (Mixed.boardFor s t) log stack trees
      (push (sourceF r) (Links.context r)) (shifted arg (origin t) (Annotation.deps t))
      (push out (Env.get trees (Links.number r)))) → Proof Δ R

def resolve (old : Arrival Δ driver gate p i g s log stack trees ctx ann refs cs f a c)
    (checked : Proof Δ (together labels ((source driver).budget p) p s log stack trees ctx ann refs cs f a c))
    (step : ∀ {F : Formula n}, Proceed (F :: Δ) driver gate p i R)
    (special : ∀ {F : Formula n}, Trigger (F :: Δ) driver gate p i R) : Proof Δ R := by
  let l := Annotation.left (pick ctx ann (neg f))
  refine casesOf (P := .eq l .zero) (Q := nonzeroTerm l) (.impIntro (branchAssumption _)) ?_
    (step (labels := labels) old.ordinary (PRA.under _ checked))
  exact special (labels := labels) ⟨liftLanding _ old.back,assumeEq,
    .impElim (PRA.under _ (.conjLeft old.back.site)) assumeEq,
    PRA.under _ old.sites,PRA.under _ old.past⟩ (PRA.under _ checked)

variable (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (ok : Proof Δ (checks labels ((source driver).budget p) p s log stack trees ctx xs cs))
include old ok

def clash (A : F) (h : Reach (startAt idx) path ⟨.clash A,o,m,Γ⟩)
    (valid : (Tree.clash A).check o m Γ = true)
    (addr : Proof Δ (.eq x (Library.address (idx,path))))
    (step : ∀ {F : Formula n}, Proceed (F :: Δ) driver gate p i R)
    (special : ∀ {F : Formula n}, Trigger (F :: Δ) driver gate p i R) : Proof Δ R := by
  have ret := Running.quotedClash A h valid addr old
  simp only [Tree.check,Bool.and_eq_true,containsAt_iff] at valid
  have eq := addr.eqTrans (exactAddress h)
  have same := ((ctxMap eq).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjLeft old.code)
  have ea := Encode.ident (Δ := Δ) (form A)
  exact resolve ret (Joint.clash ok old.data (memberBridge (presentAt same valid.2 (Encode.tag 8 ea)))
    (memberBridge (presentAt same valid.1 ea))) step special

def legal (legacy : Proof Δ (.imp (provesAt Replace.scanner x ctx)
      ((source driver).data.legalAt p (.unary .succ i))))
    (more : DeferredCases Δ x ctx w ((source driver).data.legalAt p (.unary .succ i))) :
    Proof Δ ((source driver).data.legalAt p (.unary .succ i)) :=
  old.deepLegal (Joint.guard ok) (fun {_} => Joint.diag (PRA.under _ ok)) (Joint.sound ok) legacy more

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
