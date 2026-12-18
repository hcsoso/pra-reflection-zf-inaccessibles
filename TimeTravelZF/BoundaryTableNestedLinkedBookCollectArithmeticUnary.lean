import TimeTravelZF.BoundaryTableNestedLinkedBookCollectArithmeticLift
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

namespace ArithmeticReturn
open Reindex
open Thin.Raise (tailTrees)
variable {next : Term n}

def reduced (log shelf ctx xs cs x : Term n) :=
  let h := TreeScan.argument x
  checks log shelf h (Reindex.subset ctx h xs) (Reindex.subset ctx h cs)

def parts (log shelf ctx xs cs x : Term n) :=
  let d := TreeScan.argument x
  checks log shelf (TreeScan.push (fst d) (TreeScan.push (snd d) ctx))
    (Schedule.splitRows ctx d xs) (Schedule.splitRows ctx d cs)

def raised (log shelf ctx xs cs x w : Term n) :=
  let d := TreeScan.argument x
  let y := Thin.Raise.witness ctx xs d
  checks log shelf (TreeScan.push d (imageOf Commute.targetLift ctx)) (TreeScan.push (rhs y) xs)
    (TreeScan.push (lhs (Thin.Raise.witness ctx cs d)) (tailTrees w (lhs y) ctx xs cs))

def keepLaw (k : Nat) (d : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i table pc x log labels w shelf ctx xs cs next : Term n) :=
  Formula.imp (live k init (Unary.emitAt rest) (Shared.update k (Unary.decideAt decide)) scanner a i table pc x log labels w shelf ctx xs cs next)
    (.imp (TreeScan.enabled (Keep.rule d) scanner x ctx) (.imp (checks log shelf ctx xs cs)
      (.conj (Unary.child k init rest decide scanner a i table pc x log labels w shelf ctx xs cs)
        (reduced log shelf ctx xs cs x))))

def keepProof (d : Nat) (a i table pc x log labels w shelf ctx xs cs next : Term n) :
    Proof Δ (keepLaw k d init rest decide scanner a i table pc x log labels w shelf ctx xs cs next) := by
  let P := live k init (Unary.emitAt rest) (Shared.update k (Unary.decideAt decide)) scanner a i table pc x log labels w shelf ctx xs cs next
  let Q := TreeScan.enabled (Keep.rule d) scanner x ctx
  let R := checks log shelf ctx xs cs
  have old : Proof (R :: Q :: P :: Δ) P := .logical (.premise (.succ (.succ .zero)))
  have enabled : Proof (R :: Q :: P :: Δ) Q := .logical (.premise (.succ .zero))
  have chk : Proof (R :: Q :: P :: Δ) R := .logical (.premise .zero)
  refine .impIntro (.impIntro (.impIntro (.conjIntro (Unary.keep d old enabled) ?_)))
  exact Deep.restrict chk (Links.subsetBridge d (.conjLeft (.conjRight (Keep.elim enabled))))

def keepInPRA (k : Nat) (d : Nat) (init : Program 1) (rest decide scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (keepLaw k d init rest decide scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  exact keepProof d _ _ _ _ _ _ _ _ _ _ _ _ _

def singleLaw (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i table pc x log labels w shelf ctx xs cs next : Term n) :=
  Formula.imp (live k init (Unary.emitAt rest) (Shared.update k (Unary.decideAt decide)) scanner a i table pc x log labels w shelf ctx xs cs next)
    (.imp (TreeScan.enabled Single.rule scanner x ctx) (.imp (checks log shelf ctx xs cs)
      (.conj (Unary.child k init rest decide scanner a i table pc x log labels w shelf ctx xs cs)
        (reduced log shelf ctx xs cs x))))

def singleProof (a i table pc x log labels w shelf ctx xs cs next : Term n) :
    Proof Δ (singleLaw k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next) := by
  let P := live k init (Unary.emitAt rest) (Shared.update k (Unary.decideAt decide)) scanner a i table pc x log labels w shelf ctx xs cs next
  let Q := TreeScan.enabled Single.rule scanner x ctx
  let R := checks log shelf ctx xs cs
  have old : Proof (R :: Q :: P :: Δ) P := .logical (.premise (.succ (.succ .zero)))
  have enabled : Proof (R :: Q :: P :: Δ) Q := .logical (.premise (.succ .zero))
  have chk : Proof (R :: Q :: P :: Δ) R := .logical (.premise .zero)
  refine .impIntro (.impIntro (.impIntro (.conjIntro (Unary.single old enabled) ?_)))
  let h := Single.one (Single.item x)
  have details := Single.elim enabled
  have cell := Proof.conjLeft details
  have eq : Proof (R :: Q :: P :: Δ) (.eq (TreeScan.argument x) h) :=
    (mapOne .rightCode (mapOne .pred (mapOne .leftCode (mapOne .rightCode
      (mapOne .leftCode (mapOne .pred cell)))))).eqTrans (cellArgument _ _ _ _ _ _)
  have sub := subCons (Links.memberBridge (Proof.conjLeft (Proof.conjRight details))) (subNil ctx)
  exact Deep.restrict chk ((mapTwo Lists.included eq (.refl _)).eqTrans sub)

def singleInPRA (k : Nat) (init : Program 1) (rest decide scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (singleLaw k init rest decide scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  exact singleProof _ _ _ _ _ _ _ _ _ _ _ _ _

def freshLaw (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i table pc x log labels w shelf ctx xs cs next : Term n) :=
  Formula.imp (live k init (Unary.emitAt rest) (Shared.update k (Unary.decideAt decide)) scanner a i table pc x log labels w shelf ctx xs cs next)
    (.imp (TreeScan.enabled TreeScan.Fresh.keepRule scanner x ctx) (.imp (checks log shelf ctx xs cs)
      (.conj (Unary.child k init rest decide scanner a i table pc x log labels w shelf ctx xs cs)
        (reduced log shelf ctx xs cs x))))

def freshProof (a i table pc x log labels w shelf ctx xs cs next : Term n) :
    Proof Δ (freshLaw k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next) := by
  let P := live k init (Unary.emitAt rest) (Shared.update k (Unary.decideAt decide)) scanner a i table pc x log labels w shelf ctx xs cs next
  let Q := TreeScan.enabled TreeScan.Fresh.keepRule scanner x ctx
  let R := checks log shelf ctx xs cs
  have old : Proof (R :: Q :: P :: Δ) P := .logical (.premise (.succ (.succ .zero)))
  have enabled : Proof (R :: Q :: P :: Δ) Q := .logical (.premise (.succ .zero))
  have chk : Proof (R :: Q :: P :: Δ) R := .logical (.premise .zero)
  refine .impIntro (.impIntro (.impIntro (.conjIntro (Unary.fresh old enabled) ?_)))
  let h := TreeScan.argument x
  have details := TreeScan.Fresh.keepElim enabled
  have eq := Proof.conjLeft (Proof.conjRight details)
  have cellEq : Proof (R :: Q :: P :: Δ) (.eq x (unaryCell 1 h ctx (lhs x))) :=
    (Proof.conjLeft details).eqTrans (mapTwo .nodeCode
      (mapTwo .pairCode (.refl .one) (mapTwo .pairCode (.refl (tagTerm 1 h)) eq.symmEq))
      (.refl (pair (lhs x) .zero)))
  have diag : Proof (R :: Q :: P :: Δ) (Travel.sub h h) :=
    .conjLeft (diagonalLaw.prove diagonalRules h .zero .zero)
  have inclusion := (mapTwo Lists.included (.refl h) eq).eqTrans
    (Travel.weaken TreeScan.Fresh.bank (Travel.weaken TreeScan.Fresh.banks diag))
  exact Deep.restrict chk inclusion

def freshInPRA (k : Nat) (init : Program 1) (rest decide scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (freshLaw k init rest decide scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  exact freshProof _ _ _ _ _ _ _ _ _ _ _ _ _

def insertedLaw (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i table pc x log labels w shelf ctx xs cs next : Term n) :=
  Formula.imp (live k init (Unary.emitAt rest) (Shared.update k (Unary.decideAt decide)) scanner a i table pc x log labels w shelf ctx xs cs next)
    (.imp (TreeScan.enabled insertedRule scanner x ctx) (.imp (checks log shelf ctx xs cs)
      (.conj (Unary.child k init rest decide scanner a i table pc x log labels w shelf ctx xs cs)
        (reduced log shelf ctx xs cs x))))

def insertedProof (a i table pc x log labels w shelf ctx xs cs next : Term n) :
    Proof Δ (insertedLaw k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next) := by
  let P := live k init (Unary.emitAt rest) (Shared.update k (Unary.decideAt decide)) scanner a i table pc x log labels w shelf ctx xs cs next
  let Q := TreeScan.enabled insertedRule scanner x ctx
  let R := checks log shelf ctx xs cs
  have old : Proof (R :: Q :: P :: Δ) P := .logical (.premise (.succ (.succ .zero)))
  have enabled : Proof (R :: Q :: P :: Δ) Q := .logical (.premise (.succ .zero))
  have chk : Proof (R :: Q :: P :: Δ) R := .logical (.premise .zero)
  refine .impIntro (.impIntro (.impIntro (.conjIntro (Unary.inserted old enabled) ?_)))
  have details := insertedElim enabled
  have cell := Proof.conjLeft (Proof.conjRight details)
  let t := tl (tl ctx)
  have diag : Proof (R :: Q :: P :: Δ) (Travel.sub t t) := .conjLeft (diagonalLaw.prove diagonalRules t .zero .zero)
  have inc : Proof (R :: Q :: P :: Δ) (Travel.sub (withoutSecond ctx) ctx) :=
    (mapTwo Lists.included (.refl _) (Proof.conjLeft details)).eqTrans
      (subCons (memHead _ _) (Travel.weaken (hd ctx) (Travel.weaken (hd (tl ctx)) diag)))
  have eq : Proof (R :: Q :: P :: Δ) (.eq (TreeScan.argument x) (withoutSecond ctx)) :=
    (mapOne .rightCode (mapOne .pred (mapOne .leftCode (mapOne .rightCode
      (mapOne .leftCode (mapOne .pred cell)))))).eqTrans (cellArgument _ _ _ _ _ _)
  exact Deep.restrict chk ((mapTwo Lists.included eq (.refl _)).eqTrans inc)

def insertedInPRA (k : Nat) (init : Program 1) (rest decide scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (insertedLaw k init rest decide scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  exact insertedProof _ _ _ _ _ _ _ _ _ _ _ _ _

def unpackLaw (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i table pc x log labels w shelf ctx xs cs next : Term n) :=
  Formula.imp (live k init (Unary.emitAt rest) (Shared.update k (Unary.decideAt decide)) scanner a i table pc x log labels w shelf ctx xs cs next)
    (.imp (TreeScan.enabled unpackRule scanner x ctx) (.imp (checks log shelf ctx xs cs)
      (.conj (Unary.unpacked k init rest decide scanner a i table pc x log labels w shelf ctx xs cs)
        (parts log shelf ctx xs cs x))))

def unpackProof (a i table pc x log labels w shelf ctx xs cs next : Term n) :
    Proof Δ (unpackLaw k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next) := by
  let P := live k init (Unary.emitAt rest) (Shared.update k (Unary.decideAt decide)) scanner a i table pc x log labels w shelf ctx xs cs next
  let Q := TreeScan.enabled unpackRule scanner x ctx
  let R := checks log shelf ctx xs cs
  have old : Proof (R :: Q :: P :: Δ) P := .logical (.premise (.succ (.succ .zero)))
  have enabled : Proof (R :: Q :: P :: Δ) Q := .logical (.premise (.succ .zero))
  have chk : Proof (R :: Q :: P :: Δ) R := .logical (.premise .zero)
  refine .impIntro (.impIntro (.impIntro (.conjIntro (Unary.unpack old enabled) ?_)))
  have rows := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjLeft old)))
  exact split rows chk (Links.memberBridge (.conjLeft (.conjRight (unpackElim enabled))))

def unpackInPRA (k : Nat) (init : Program 1) (rest decide scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (unpackLaw k init rest decide scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  exact unpackProof _ _ _ _ _ _ _ _ _ _ _ _ _

def witnessLaw (k : Nat) (init : Program 1) (rest decide : Program 3)
    (a i table pc x log labels w shelf ctx xs cs next : Term n) :=
  Formula.imp (live k init (Unary.emitAt rest) (Shared.update k (Unary.decideAt decide)) Replace.scanner a i table pc x log labels w shelf ctx xs cs next)
    (.imp (TreeScan.enabled witnessRule Replace.scanner x ctx) (.imp (checks log shelf ctx xs cs)
      (.conj (Unary.childAt k init rest decide a i table pc x log labels w shelf ctx xs cs)
        (raised log shelf ctx xs cs x w))))

def witnessProof (a i table pc x log labels w shelf ctx xs cs next : Term n) :
    Proof Δ (witnessLaw k init rest decide a i table pc x log labels w shelf ctx xs cs next) := by
  let P := live k init (Unary.emitAt rest) (Shared.update k (Unary.decideAt decide)) Replace.scanner a i table pc x log labels w shelf ctx xs cs next
  let Q := TreeScan.enabled witnessRule Replace.scanner x ctx
  let R := checks log shelf ctx xs cs
  have old : Proof (R :: Q :: P :: Δ) P := .logical (.premise (.succ (.succ .zero)))
  have enabled : Proof (R :: Q :: P :: Δ) Q := .logical (.premise (.succ .zero))
  have chk : Proof (R :: Q :: P :: Δ) R := .logical (.premise .zero)
  refine .impIntro (.impIntro (.impIntro (.conjIntro (Unary.stepWitness old enabled) ?_)))
  have rows := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjLeft old)))
  exact openWitness rows chk (Links.memberBridge (.conjLeft (.conjRight (Cert.Vault.witnessFacts enabled))))

def witnessInPRA (k : Nat) (init : Program 1) (rest decide : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (witnessLaw k init rest decide (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  exact witnessProof _ _ _ _ _ _ _ _ _ _ _ _ _

end ArithmeticReturn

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
