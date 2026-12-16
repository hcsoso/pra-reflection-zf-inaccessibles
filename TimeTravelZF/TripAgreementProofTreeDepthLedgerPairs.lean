import TimeTravelZF.TripAgreementProofTreeDepthLedgerRetarget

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

variable (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (joint : Proof Δ (checks labels ((source driver).budget p) p s log stack trees ctx xs cs))
include old joint

def splitPair (left : Proof Δ (mem ctx f)) (right : Proof Δ (mem ctx h))
    (denied : Proof Δ (mem ctx (neg (joinCode 9 f h)))) :
    Proof Δ (together labels ((source driver).budget p) p s log stack trees ctx ann refs cs
      (joinCode 9 f h) (Cert.Vault.pairArg ctx xs f h) (Store.joined w ctx xs cs f h)) := by
  have l := Store.lookup old.data left
  have r := Store.lookup old.data right
  have active := State.active (Joint.book joint)
  exact .conjIntro (Guard.splitPair old.data (Joint.guard joint) left right denied)
    (.conjIntro (Deep.splitPair old.data (Joint.sound joint) left right denied)
      (State.invoke (Joint.book joint) old.data (.conjLeft (Joint.guard joint)) denied
        (Reframe.join .zero l r) (TreeCheck.combine
          (Rebind.preserve (.conjLeft l) (TreeCheck.select active left))
          (Rebind.preserve (.conjLeft r) (TreeCheck.select active right)))))

def split (A B : F) (u v : Tree)
    (h : Reach (startAt idx) path ⟨.split A B u v,o,m,Γ⟩)
    (ok : Library.Site.Valid ⟨.split A B u v,o,m,Γ⟩)
    (addr : Proof Δ (.eq x (Library.address (idx,path))))
    (step : ∀ {F : Formula n}, Proceed (F :: Δ) driver gate p i R)
    (special : ∀ {F : Formula n}, Trigger (F :: Δ) driver gate p i R) : Proof Δ R := by
  have ret := Running.quotedSplit A B u v h ok addr old
  simp only [Library.Site.Valid,Normal,Tree.check,Bool.and_eq_true,containsAt_iff] at ok
  obtain ⟨⟨ma,mb,rfl,rfl⟩,⟨⟨no,_⟩,_⟩⟩ := ok
  have eq := addr.eqTrans (exactAddress h)
  have same := ((ctxMap eq).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjLeft old.code)
  have ea := Encode.ident (Δ := Δ) (form A)
  have eb := Encode.ident (Δ := Δ) (form B)
  have denied := memberBridge (presentAt same no (Encode.tag 8 (Encode.tag 9 (Encode.join ea eb))))
  exact resolve ret (splitPair old joint (memberBridge (presentAt same ma ea))
    (memberBridge (presentAt same mb eb)) denied) step special

def unpack (A B : F) (u : Tree) (lt : idx < 13)
    (h : Reach (startAt idx) path ⟨.unpack A B u,o,m,Γ⟩)
    (ok : (Tree.unpack A B u).check o m Γ = true)
    (addr : Proof Δ (.eq x (Library.address (idx,path))))
    (bound : Proof Δ (Internal.lower (size (Env.obj w)) (.numeral o)))
    (step : Proceed Δ driver gate p i R) : Proof Δ R := by
  have st := Running.quotedUnpack A B u lt h ok addr bound old
  simp only [Tree.check,Bool.and_eq_true,containsAt_iff] at ok
  have eq := addr.eqTrans (exactAddress h)
  have same := ((ctxMap eq).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjLeft old.code)
  have key := Encode.join (Encode.ident (Δ := Δ) (form A)) (Encode.ident (form B))
  have hit := memberBridge (presentAt same ok.1 (Encode.tag 9 key))
  have tree := Store.lookup old.data hit
  have kids := Proof.conjRight (ProofTree.split (Proof.conjLeft tree))
  have env := Proof.conjRight tree
  have pair := TreeCheck.split (Proof.conjLeft tree)
    (TreeCheck.select (State.active (Joint.book joint)) hit)
  have rows := Context.add (Context.add (Store.current old.data)
    (Context.changeEnv env (Context.useExact (.conjRight kids))))
    (Context.changeEnv env (Context.useExact (.conjLeft kids)))
  exact step (labels := Support.Check.Origin.next labels .one) st
    (.conjIntro (Guard.unpack g old.data (Joint.guard joint) hit)
      (.conjIntro (Deep.unpack old.data (Joint.sound joint) hit)
        (State.plain (State.add (State.add (Joint.book joint) (.conjRight pair)) (.conjLeft pair))
          (index s g) .one (.conjLeft (Joint.guard joint)) rows)))

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
