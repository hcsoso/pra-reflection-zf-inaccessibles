import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealLeastArchive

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

namespace Minimum.Build
open Seal
variable {tape : Term n}

def moveRecords {tape' : Term n} (el : Proof Δ (.eq labels next)) (et : Proof Δ (.eq tape tape'))
    (eq : Proof Δ (.eq log l)) (h : Proof Δ (Records.valid next tape' N p s l)) :
    Proof Δ (Records.valid labels tape N p s log) :=
  moveEntries et (mapTwo .pairCode (mapTwo .pairCode el et)
    (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _) eq)))) h

def recordFamily (A : F) : Family A where
  holds N p _ out _ _ _ z extra := Records.valid (fst extra) (snd extra) N p out (book z)
  free := by intros; exact .eq _ _
  subst := by
    intros
    simp only [Records.valid,Records.params,ProofTree.config,Entries.allAt,Inputs.passes,Inputs.bad,
      book,fst,snd,size,pair,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero]
  grow := fun _ _ h _ e => moveRecords (.refl _) (.refl _)
    (Annotation.head (Annotation.head e)) (Records.append _ h)

def generationPages (A : F) (x k : Term n)
    (budget : Proof Δ (funds A N s w))
    (store : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (denied : Proof Δ (mem ctx (neg (goal A))))
    (old : Proof Δ (LeftPlan.pages labels tape N p s log)) :
    let d := pick ctx xs (neg (goal A))
    let c := pick ctx cs (neg (goal A))
    let z := generation A N s x k d w c log stack trees
    Proof Δ (LeftPlan.pages (Support.Check.Origin.next labels (lengthTwo k))
      (Support.Check.Origin.next tape (lengthTwo k)) N p (post N s x k) (book z)) := by
  let d := pick ctx xs (neg (goal A))
  let c := pick ctx cs (neg (goal A))
  let L := Support.Check.Origin.next labels (lengthTwo k)
  let T := Support.Check.Origin.next tape (lengthTwo k)
  have e := start (Δ := Δ) A (seed A w d c log stack trees) N (mid N s x (lengthTwo k)) d w
  have base := beginVerified A x k (Proof.conjLeft (Proof.conjRight store))
    (Context.select (Store.current store) denied)
  have pages := LeftPlan.Pages.plain old x (lengthTwo k)
  have init := moveRecords (pairFields.left L T) (pairFields.right L T)
    (Annotation.head (Annotation.head e)) (LeftPlan.Pages.records pages)
  have final := Proof.conjRight ((recordFamily A).through (extra := pair L T) budget
    (.conjIntro base init) (withinSelf _))
  exact .conjIntro (.conjLeft pages) (.conjIntro (.conjLeft (.conjRight pages))
    (.conjIntro (LeftPlan.Pages.board pages) (.conjIntro (LeftPlan.Pages.lengths pages)
      (.conjIntro (LeftPlan.Pages.boundTo pages)
        (moveRecords (pairFields.left L T).symmEq (pairFields.right L T).symmEq (.refl _) final)))))

end Minimum.Build
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
