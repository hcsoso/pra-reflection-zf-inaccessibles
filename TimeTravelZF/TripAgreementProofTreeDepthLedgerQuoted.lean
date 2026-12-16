import TimeTravelZF.TripAgreementProofTreeDepthLedgerInstance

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

def quotedObjectInstance (A : F) (b : Nat) (u : Tree)
    (h : Reach (startAt idx) path ⟨.instanceAt A b u,o,m,Γ⟩)
    (ok : Library.Site.Valid ⟨.instanceAt A b u,o,m,Γ⟩)
    (addr : Proof Δ (.eq x (Library.address (idx,path))))
    (bound : Proof Δ (Internal.lower (size (Env.obj w)) (.numeral o)))
    (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (joint : Proof Δ (checks labels ((source driver).budget p) p s log stack trees ctx xs cs))
    (step : ∀ {F : Formula n}, Proceed (F :: Δ) driver gate p i R)
    (special : ∀ {F : Formula n}, Trigger (F :: Δ) driver gate p i R) : Proof Δ R := by
  have ret := Running.quotedObjectInstance A b u h ok addr bound old
  simp only [Library.Site.Valid,Normal,Tree.check,Bool.and_eq_true,containsAt_iff] at ok
  obtain ⟨⟨pos,rfl⟩,⟨⟨fit,negative⟩,_⟩⟩ := ok
  have eq := addr.eqTrans (exactAddress h)
  have same := ((ctxMap eq).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjLeft old.code)
  have ea := Encode.ident (Δ := Δ) (form A)
  have no := memberBridge (presentAt same negative (Encode.tag 8 (Encode.tag 10 ea)))
  let y := val (n := n) (form (A.inst b))
  have prem : Proof (Δ) (.eq (Exit.premise (TreeScan.clashCell y (deniedCtx y ctx))) y) :=
    Inst.suppliedEq (cellContext _ _ _ _ _)
  have hit := memberBridge (presentAt same pos prem.symmEq)
  have inside : Proof Δ (inRange (Env.obj w) (val (lit b))) :=
    replaceBound (.refl _) (mapOne .succ (numeralEquation Encode.args b).symmEq)
      (extendBound bound (Raise.numeralLe (b+1) o (of_decide_eq_true fit)))
  exact resolve ret (objectInstance A b old.data inside old.live joint prem hit no) step special

def quotedNumberInstance (A : F) (b : Num) (u : Tree)
    (h : Reach (startAt idx) path ⟨.instanceN A b u,o,m,Γ⟩)
    (ok : Library.Site.Valid ⟨.instanceN A b u,o,m,Γ⟩)
    (addr : Proof Δ (.eq x (Library.address (idx,path))))
    (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (joint : Proof Δ (checks labels ((source driver).budget p) p s log stack trees ctx xs cs))
    (step : ∀ {F : Formula n}, Proceed (F :: Δ) driver gate p i R)
    (special : ∀ {F : Formula n}, Trigger (F :: Δ) driver gate p i R) : Proof Δ R := by
  have ret := Running.quotedNumberInstance A b u h ok addr old
  simp only [Library.Site.Valid,Normal,Tree.check,Bool.and_eq_true,containsAt_iff] at ok
  obtain ⟨⟨pos,rfl⟩,⟨⟨fit,negative⟩,_⟩⟩ := ok
  have eq := addr.eqTrans (exactAddress h)
  have same := ((ctxMap eq).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjLeft old.code)
  have ea := Encode.ident (Δ := Δ) (form A)
  have no := memberBridge (presentAt same negative (Encode.tag 8 (Encode.tag 11 ea)))
  let y := val (n := n) (form (A.instN b))
  have prem : Proof (Δ) (.eq (Exit.premise (TreeScan.clashCell y (deniedCtx y ctx))) y) :=
    Inst.suppliedEq (cellContext _ _ _ _ _)
  have hit := memberBridge (presentAt same pos prem.symmEq)
  exact resolve ret (numericInstance A b old.data joint prem hit no) step special

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
