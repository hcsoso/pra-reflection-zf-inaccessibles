import TimeTravelZF.BoundaryTableNestedLinkedBookCollectRecover
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c : Term n}

variable {N p u v s t r m : Term n}
open Target (packed savedPage runBatch)
open Source (cell)

namespace Merge
variable {z w q : Term n}

open Sequence.Journey (addr)
variable {l o f h : Term n}

namespace Reserve
variable {A B C D E F L H J : Term n}

namespace History
variable {R S : Term n}

namespace Generate
variable {policy : Program 3}

namespace Command
variable {cfg : Header n} {src : Row n} {e : Term n}

namespace Launch
variable {driver : Program 3}

namespace BankSeed
variable {X W I U V : Term n}

namespace Numerals
variable {M : Term n}

namespace Batch
variable {P Q : Term n}

namespace Supply
open Travel.Agreement Travel.Agreement.ProofTree.Depth
open TreeScan.Library (Site Reach)
open TreeScan.Library.Encode (code val)
open Source.Quote (num)
variable {pc xs : Term n} {idx depth nums : Nat} {term : Aux.Num} {Γ : Aux.Ctx}
variable {PC EnvCode Values fallback : Program 3}

namespace Physical
open ChoiceBatch (Link linked)
variable {log ctx cs key mark pivot tick₁ tick₂ credit hist₁ hist₂ : Term n}

open Travel.Agreement.ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Track.Batch (noteAt refAt)
variable {receiver : Term n}


namespace Opening
namespace Birth
open Cert.Vault.Special
open Prefix.Check (entries)
variable {ar past : Term n}

namespace OrdinaryCall
variable {table frame deps ann kids : Term n}

open Annotation (keyDot markDot keyData markData counter)
open Travel.Funding (required depth demand)

namespace TableCopy

namespace Nested
open Track.Batch (baseAt packet images)
open Annotation (consEq)
variable {bound v₀ : Term n}

open Track.Batch (Directed)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (riseSaved)
variable {dst : Row n}

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (carryAgreement)
open Copy
namespace Shelf
open ProofTree.Context (owner equalEnv)
open Parametric.Checked (give take)
variable {Y Z : Term n} {src₀ dst₀ : Row n}

namespace Fresh
variable {shelf : Term n}
open Lowering

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct.Feedback
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.Positive.FirstCut (pairCommand pairEq)
variable {init : Program 1} {rest decide : Program 3} {one : Bool}

namespace Dispatch

namespace Decode
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (proofValue)

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (cutWidth)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control renaming recover → recoverCurrent
variable {scanner : Program 3}

namespace SourceLog

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (cutGrade)

namespace Schedule

namespace Controller
variable {emit : Program 3}

namespace Labels
open Transfer.Dest
open Cert.Vault.Special.Mixed (selectLive selectZero)
open Depth.Ledger
variable {labels : Term n}

namespace Active
open ObjectWalk ObjectWalk.Joint
open Travel.Agreement.Occurrence
open Nested.Right (moved projections renew)


namespace Edges
open Travel.Birth (boundedEdge)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control
  (projectEdge unpackEdge birthEdge chargeEdge)
open Ledger.Facts (pt)

namespace Source

namespace Selected
open Separate
open Support.Check.Origin (leftHole rightHole)

namespace Tail
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (leftGeometry riseReturned syncSaved)

namespace Book
open Store (ctxOf xsOf pageOf)

namespace Collection

namespace Shared

def flag (code : Term n) := fst (snd (snd (snd (snd (snd (snd (snd code)))))))

def dispatch (k : Nat) (row g : Term n) :=
  let code := snd row
  Term.ternary Prepare.router g (fst row)
    (.ternary .ifZero (flag code) (.binary (Resume.select k) g code)
      (.binary (Restart.select k) g code))

def callback (k : Nat) : Program 3 :=
  Test.term (dispatch k (.var 1) (.var 2))

def update (k : Nat) (fallback : Program 3) := switchAt 15 (callback k) fallback

def read (clock v g x : Term n) (k : Nat) (fallback : Program 3) :
    let code := tagged 14 x
    Proof Δ (.eq (.ternary (update k fallback) clock (pair v code) g)
      (.ternary Prepare.router g v
        (.ternary .ifZero (flag code) (.binary (Resume.select k) g code)
          (.binary (Restart.select k) g code)))) := by
  let code := tagged 14 x
  let row := pair v code
  have e := Test.termEq (Δ := Δ) (Generate.triple clock row g)
    (dispatch k (.var 1) (.var 2))
  simp only [dispatch,flag,fst,snd,Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst] at e
  have r : Proof Δ (.eq (snd row) code) := pairFields.right _ _
  have tag := mapOne .leftCode (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode
    (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode r)))))))
  exact (hit 14 _ _ _ _ _ _).eqTrans (e.eqTrans (mapThree Prepare.router (.refl _)
    (pairFields.left _ _) (mapThree .ifZero tag (mapTwo (Resume.select k) (.refl _) r)
      (mapTwo (Restart.select k) (.refl _) r))))

def tagOf (eq : Proof Δ (.eq q (Block.endLink k policy g i x z (pair l y)))) :
    Proof Δ (.eq (flag q) l) :=
  leftField (rightField (rightField (rightField (rightField (rightField (rightField (rightField eq)))))))

variable {fallback : Program 3}

def queue (req : Proof Δ (.eq (Block.queued k init rest (update k fallback) g i)
    (Block.beginLink x z (pair l y)))) :
    let d := update k fallback
    let pol := Block.policyAt k init rest d
    let code := Block.exitCode k init rest d g i
    let j := Ordinary.bump 4 i
    Proof Δ (.eq (Block.queued k init rest d g j)
      (.ternary Prepare.router g (Batch.Mixed.reg k pol g j)
        (.ternary .ifZero l (.binary (Resume.select k) g code) (.binary (Restart.select k) g code)))) := by
  have tick := Prepare.finalTick req
  have flagEq := tagOf (Proof.conjRight (Block.traceLink req))
  exact tick.eqTrans ((read _ _ _ _ _ _).eqTrans (mapThree Prepare.router (.refl _) (.refl _)
    (mapThree .ifZero flagEq (.refl _) (.refl _))))

def insert {next : Term n}
    (pre : Proof Δ (live k init rest (update k fallback) scanner a i table pc x log labels w shelf ctx xs cs next))
    (en : Proof Δ (TreeScan.enabled (Leaf.rule 18 Leaf.insertKeys) scanner x ctx)) :
    Proof Δ (nextState k init rest (update k fallback) scanner a i x table log pc labels w shelf ctx cs) := by
  have args := Book.enter pre (Book.enable pre en)
  have old := Prepare.enter (Prepare.realize args)
  have done := Selected.returnProof old
  have branch := Restart.live old done (Book.nonzero pre en)
  have keep := Book.carry old (Proof.conjLeft (Proof.conjRight pre))
  have route := queue (Proof.conjLeft (Proof.conjRight old))
  have out := route.eqTrans (mapThree Prepare.router (.refl _) (.refl _)
    (selectLive _ _ (nodeLive _ _)))
  exact .conjIntro branch (.conjIntro (.conjLeft keep) (.conjIntro (.conjRight keep) out))

def nextCollection (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i x table log pc labels w shelf ctx cs : Term n) :=
  let g := SourceBudget.input k a
  let j := Ordinary.bump 4 i
  let code := Block.exitCode k init rest decide g i
  let out := logAt k init rest decide a i pc x log w
  let z := ticket x ctx cs
  let t := note z
  let q := Term.binary (Collection.direct k) g code
  let pool := Travel.snoc shelf .zero
  live k init rest decide scanner a j table (.unary .succ (counter t)) (Annotation.left t)
    out (padLabels labels 7) (ProofTree.Context.resume t) pool
    (TreeScan.push (source z) (savedCtx z))
    (TreeScan.push (fst (snd (snd q))) (savedXs z))
    (TreeScan.push (returnTree k z w (target x) q) (savedTrees pool z))
    (.binary (Resume.select k) g code)

def collect {next : Term n}
    (pre : Proof Δ (live k init rest (update k fallback) scanner a i table pc x log labels w shelf ctx xs cs next))
    (en : Proof Δ (TreeScan.enabled Replace.rule scanner x ctx)) :
    Proof Δ (nextCollection k init rest (update k fallback) scanner a i x table log pc labels w shelf ctx cs) := by
  have done := Collection.recover pre en
  have route := queue (request pre en)
  have out := route.eqTrans (mapThree Prepare.router (.refl _) (.refl _) (zeroBranch _ _))
  exact .conjIntro (.conjLeft done) (.conjIntro (.conjLeft (.conjRight done))
    (.conjIntro (.conjRight (.conjRight done)) out))

end Shared

end Collection

end Book

end Tail

end Selected

end Source

end Edges

end Active

end Labels

end Controller

end Schedule

end SourceLog

end Decode

end Dispatch

end Fresh
end Shelf
end Nested

end TableCopy
end OrdinaryCall
end Birth
end Opening
end Physical
end Supply
end Batch
end Numerals
end BankSeed
end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
