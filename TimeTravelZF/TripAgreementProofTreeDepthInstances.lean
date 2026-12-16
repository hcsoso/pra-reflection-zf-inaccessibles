import TimeTravelZF.TripAgreementProofTreeDepthArrive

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

def Running.quotedObjectInstance (A : F) (b : Nat) (u : Tree)
    (h : Reach (startAt idx) path ⟨.instanceAt A b u,o,m,Γ⟩)
    (ok : Library.Site.Valid ⟨.instanceAt A b u,o,m,Γ⟩)
    (addr : Proof Δ (.eq x (Library.address (idx,path))))
    (bound : Proof Δ (Internal.lower (size (Env.obj w)) (.numeral o)))
    (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs) :
    let y := val (form (A.inst b))
    let child := TreeScan.clashCell y (deniedCtx y ctx)
    Arrival Δ driver gate p i g s log stack trees ctx ann refs cs (tagTerm 10 (val (form A)))
      (Cert.Vault.instArg w (val (lit b)) ctx xs child)
      (ObjectLift.packed A b w (Exit.get ctx xs (Exit.premise child))
        (pick ctx cs (Exit.premise child))) := by
  simp only [Library.Site.Valid,Normal,Tree.check,Bool.and_eq_true,containsAt_iff] at ok
  obtain ⟨⟨pos,rfl⟩,⟨⟨fit,negative⟩,_⟩⟩ := ok
  have eq := addr.eqTrans (exactAddress h)
  have same := ((ctxMap eq).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjLeft old.code)
  have ea := Encode.ident (Δ := Δ) (form A)
  have eb := Encode.ident (Δ := Δ) (form (A.inst b))
  have key := Encode.join ea (Encode.ident (lit b))
  have child := tip eb (cons (Encode.tag 8 eb) same)
  have shape := Encode.one 7 key same child
  have active := old.change (eq.eqTrans shape)
  have no := memberBridge (presentAt same negative (Encode.tag 8 (Encode.tag 10 ea)))
  let y := val (n := n) (form (A.inst b))
  have prem : Proof (Δ) (.eq (Exit.premise (TreeScan.clashCell y (deniedCtx y ctx))) y) :=
    Inst.suppliedEq (cellContext _ _ _ _ _)
  have hit := memberBridge (presentAt same pos prem.symmEq)
  exact old.arrive no (Store.objectStep (.conjLeft old.sites) old.data A b o (of_decide_eq_true fit)
    active.run.site.sync bound old.live prem hit no)

def Running.quotedNumberInstance (A : F) (b : Num) (u : Tree)
    (h : Reach (startAt idx) path ⟨.instanceN A b u,o,m,Γ⟩)
    (ok : Library.Site.Valid ⟨.instanceN A b u,o,m,Γ⟩)
    (addr : Proof Δ (.eq x (Library.address (idx,path))))
    (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs) :
    let y := val (form (A.instN b))
    let child := TreeScan.clashCell y (deniedCtx y ctx)
    Arrival Δ driver gate p i g s log stack trees ctx ann refs cs (tagTerm 11 (val (form A)))
      (Cert.Vault.numArg w (val (num b)) ctx xs child)
      (NumericLift.packed A b w (Exit.get ctx xs (Exit.premise child))
        (pick ctx cs (Exit.premise child))) := by
  simp only [Library.Site.Valid,Normal,Tree.check,Bool.and_eq_true,containsAt_iff] at ok
  obtain ⟨⟨pos,rfl⟩,⟨⟨fit,negative⟩,_⟩⟩ := ok
  have eq := addr.eqTrans (exactAddress h)
  have same := ((ctxMap eq).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjLeft old.code)
  have ea := Encode.ident (Δ := Δ) (form A)
  have eb := Encode.ident (Δ := Δ) (form (A.instN b))
  have key := Encode.join ea (Encode.ident (num b))
  have child := tip eb (cons (Encode.tag 8 eb) same)
  have shape := Encode.one 9 key same child
  have active := old.change (eq.eqTrans shape)
  have no := memberBridge (presentAt same negative (Encode.tag 8 (Encode.tag 11 ea)))
  let y := val (n := n) (form (A.instN b))
  have prem : Proof (Δ) (.eq (Exit.premise (TreeScan.clashCell y (deniedCtx y ctx))) y) :=
    Inst.suppliedEq (cellContext _ _ _ _ _)
  have hit := memberBridge (presentAt same pos prem.symmEq)
  exact old.arrive no (Store.numberStep (.conjLeft old.sites) old.data A b
    active.run.site.sync prem hit no)
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
