import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealRegularCases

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

def guardedLog (N s labels log : Term n) :=
  Formula.conj (Clear.archive log) (SetLog.valid N s labels log)

def castGuarded (eq : Proof Δ (.eq log l)) (old : Proof Δ (guardedLog N s labels l)) :
    Proof Δ (guardedLog N s labels log) :=
  .conjIntro (moveEntries eq (.refl _) (.conjLeft old))
    (.conjIntro (moveEntries eq (.refl _) (.conjLeft (.conjRight old)))
      (moveEntries eq (.refl _) (.conjRight (.conjRight old))))

def guardedFamily (A : F) : Family A where
  holds N _ _ out _ _ _ z labels := guardedLog N out labels (book z)
  free := by
    intros
    repeat' first | apply QuantifierFree.conj | exact .eq _ _
  subst := by
    intros
    simp only [guardedLog,Clear.archive,SetLog.valid,Entries.allAt,Inputs.passes,Inputs.bad,
      book,fst,size,pair,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero]
  grow := by
    intro m Γ N p b out d w j z labels t rows savedOld old _hit e
    apply castGuarded (Annotation.head (Annotation.head e))
    exact .conjIntro (Clear.special _ _ _ _ _ _ _ _ _ _ (.conjLeft old))
      (SetLog.skip (.conjRight old) (SetLog.noMinimum _ _ _ _ _ _ _ _ _ _ _ _ _))

def generationGuard (A : F) (x k : Term n)
    (budget : Proof Δ (funds A N s w))
    (store : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (denied : Proof Δ (mem ctx (neg (goal A))))
    (old : Proof Δ (guardedLog N s labels log)) :
    let d := pick ctx xs (neg (goal A))
    let c := pick ctx cs (neg (goal A))
    let z := generation A N s x k d w c log stack trees
    Proof Δ (guardedLog N (post N s x k) (Support.Check.Origin.next labels (lengthTwo k)) (book z)) := by
  let d := pick ctx xs (neg (goal A))
  let c := pick ctx cs (neg (goal A))
  have e := start (Δ := Δ) A (seed A w d c log stack trees) N (mid N s x (lengthTwo k)) d w
  have base := beginVerified A x k (Proof.conjLeft (Proof.conjRight store))
    (Context.select (Store.current store) denied)
  have init := castGuarded (Annotation.head (Annotation.head e))
    (Proof.conjIntro (Proof.conjLeft old)
      (SetLog.draw x (lengthTwo k) (blankDraw labels (lengthTwo k)) (Proof.conjRight old)))
  exact .conjRight ((guardedFamily A).through budget (.conjIntro base init) (withinSelf _))

end Minimum.Build
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
