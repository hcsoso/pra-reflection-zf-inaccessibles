import TimeTravelZF.TripAgreementProofTreeDepthWeaken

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

structure Arrival (Δ : List (Formula n)) (driver : Program 4) (gate : Program 1)
    (p i g s log stack trees ctx ann refs cs f arg c : Term n) where
  back : Store.landingAt Δ driver gate p i g s log stack trees ctx ann refs cs f arg c
  sites : Proof Δ (Depth.sites gate log)
  past : Proof Δ (origins log)
  ordinary :
    let nz := nonzeroTerm (Annotation.left (pick ctx ann (neg f)))
    let out := Term.binary Path.Copy.applyCode (pick ctx cs (neg f)) c
    let t := pick ctx ann (neg f)
    let r := pick ctx refs (neg f)
    let z := pointer out
    Running (nz :: Δ) driver gate p (.unary .succ i) (Mixed.traceFor g t) (Mixed.boardFor s t)
      (Annotation.left t) (push (sourceF r) (Links.context r)) (.unary .succ (counter t))
      (Mixed.frameFor t) (shifted arg (origin t) (Annotation.deps t)) log stack trees
      (push (noteAt z) (notes r)) (push (refAt z) (children r))
      (push z (Env.get stack (Links.number r))) (push out (Env.get trees (Links.number r)))

def Running.arrive {arg : Term n}
    (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (denied : Proof Δ (mem ctx (neg f)))
    (back : Store.landingAt Δ driver gate p i g s log stack trees ctx ann refs cs f arg c) :
    Arrival Δ driver gate p i g s log stack trees ctx ann refs cs f arg c :=
  ⟨back,old.sites,old.past,
    (old.weaken _).resume (PRA.under _ denied) (liftLanding _ back) (branchAssumption _)⟩

def Running.quotedClash (A : F) (h : Reach (startAt idx) path ⟨.clash A,o,m,Γ⟩)
    (ok : (Tree.clash A).check o m Γ = true)
    (addr : Proof Δ (.eq x (Library.address (idx,path))))
    (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs) :
    let a := val (form A)
    Arrival Δ driver gate p i g s log stack trees ctx ann refs cs a (pick ctx xs a) (pick ctx cs a) := by
  simp only [Tree.check,Bool.and_eq_true,containsAt_iff] at ok
  have eq := addr.eqTrans (exactAddress h)
  have same := ((ctxMap eq).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjLeft old.code)
  have ea := Encode.ident (Δ := Δ) (form A)
  have active := old.change (eq.eqTrans (tip ea same))
  have no := memberBridge (presentAt same ok.2 (Encode.tag 8 ea))
  exact old.arrive no (Store.clashStep (.conjLeft old.sites) old.data active.run.site.sync no
    (memberBridge (presentAt same ok.1 ea)))

def Running.quotedSplit (A B : F) (u v : Tree)
    (h : Reach (startAt idx) path ⟨.split A B u v,o,m,Γ⟩)
    (ok : Library.Site.Valid ⟨.split A B u v,o,m,Γ⟩)
    (addr : Proof Δ (.eq x (Library.address (idx,path))))
    (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs) :
    let a := val (form A)
    let b := val (form B)
    Arrival Δ driver gate p i g s log stack trees ctx ann refs cs (joinCode 9 a b)
      (Cert.Vault.pairArg ctx xs a b) (Store.joined w ctx xs cs a b) := by
  simp only [Library.Site.Valid,Normal,Tree.check,Bool.and_eq_true,containsAt_iff] at ok
  obtain ⟨⟨ma,mb,rfl,rfl⟩,⟨⟨no,_⟩,_⟩⟩ := ok
  have eq := addr.eqTrans (exactAddress h)
  have same := ((ctxMap eq).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjLeft old.code)
  have ea := Encode.ident (Δ := Δ) (form A)
  have eb := Encode.ident (Δ := Δ) (form B)
  have pairEq := Encode.join ea eb
  have shape := Encode.cell 2 (Encode.tag 4 pairEq) same
    (tip ea (cons (Encode.tag 8 ea) same)) (tip eb (cons (Encode.tag 8 eb) same))
  have active := old.change (eq.eqTrans shape)
  have denied := memberBridge (presentAt same no (Encode.tag 8 (Encode.tag 9 pairEq)))
  exact old.arrive denied (Store.splitStep (.conjLeft old.sites) old.data active.run.site.sync
    (memberBridge (presentAt same ma ea)) (memberBridge (presentAt same mb eb)) denied)
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
