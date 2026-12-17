import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealLeastSaved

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

def drawingFamily (A : F) : Family A where
  holds N _ b out d w j z extra := drawingStage A N b out d w j z (fst extra) (snd extra)
  free := by
    intros
    repeat' first | apply QuantifierFree.conj | exact .eq _ _
  subst := by
    intros
    simp only [drawingStage,drawingArchive,PhysicalSaved.valid,PhysicalSaved.config,
      ArchiveCheck.valid,ArchiveCheck.config,GeometryArchive.valid,GeometryArchive.config,
      drawingLeaves,Physical.aligned,Seal.Tree.aligned,Geometry.aligned,Entries.allAt,
      Inputs.aligned,Inputs.passes,Inputs.bad,Inputs.bundle,board,view,pageAt,layer,loop,
      Birth.roof,Birth.born,contextAt,receiver,parameters,rest,mapped,indices,stackAt,data,
      count,dots,book,proofs,savedProofs,neg,push,Term.numeral,val,size,pair,fst,snd,
      Formula.subst,Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_zero]
  grow := fun rows _ h hit e => saveDrawing A rows h hit e

def generationDrawing (A : F) (x k : Term n)
    (budget : Proof Δ (funds A N s w))
    (store : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (denied : Proof Δ (mem ctx (neg (goal A))))
    (moved : Proof Δ (drawingArchive labels tape (post N s x k) log trees)) :
    let d := pick ctx xs (neg (goal A))
    let c := pick ctx cs (neg (goal A))
    let z := generation A N s x k d w c log stack trees
    Proof Δ (drawingArchive labels tape (post N s x k) (book z) (savedProofs z)) := by
  let d := pick ctx xs (neg (goal A))
  let c := pick ctx cs (neg (goal A))
  let extra := pair labels tape
  have e := start (Δ := Δ) A (seed A w d c log stack trees) N (mid N s x (lengthTwo k)) d w
  have base := beginVerified A x k (Proof.conjLeft (Proof.conjRight store))
    (Context.select (Store.current store) denied)
  have init := unpackDrawing e (castDrawing (pairFields.left labels tape)
    (pairFields.right labels tape) (.refl _) (.refl _) moved)
  have final := Proof.conjRight ((drawingFamily A).through (extra := extra) budget
    (.conjIntro base (.conjIntro init (startDrawing A _ _ _ _ e))) (withinSelf _))
  exact castDrawing (pairFields.left labels tape).symmEq (pairFields.right labels tape).symmEq
    (.refl _) (.refl _) (.conjLeft final)

end Minimum.Build
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
