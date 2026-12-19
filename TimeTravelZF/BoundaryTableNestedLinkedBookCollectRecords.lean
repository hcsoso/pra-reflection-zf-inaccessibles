import TimeTravelZF.BoundaryTableNestedLinkedBookCollectService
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

def advanceTriple (e : Proof Δ (.eq (tape k init emit decide g i) labels))
    (cmd : Proof Δ (.eq (Batch.Mixed.action k (strategy k init emit decide) g i) (Batch.Mixed.requestInsert x)))
    (q : Proof Δ (.eq (saved k init emit decide g i) (Block.beginLink x z (pair .zero y)))) :
    Proof Δ (.eq (tape k init emit decide g (.unary .succ i))
      (padLabels (Travel.snoc labels .zero) 2)) := by
  have live : Proof Δ (nonzeroTerm (fst (Batch.Mixed.action k (strategy k init emit decide) g i))) :=
    .impIntro (.impElim (.succNotZero _) ((PRA.under _ (leftField cmd)).symmEq.eqTrans assumeEq))
  have tag := Cert.Vault.Special.Mixed.selectZero .zero (tagTerm 1 (tl (fst (snd (snd (snd (saved k init emit decide g i))))))) (leftField (rightField (rightField (rightField q))))
  have add := mapTwo Arithmetic.Program.Batch.extend (mapTwo .nodeCode tag (Proof.refl .zero)) (Proof.refl labels)
  have pad (d : Nat) : Proof Δ (.eq (padLabels (Travel.snoc labels (labelAt k init emit decide g i)) d)
      (padLabels (Travel.snoc labels .zero) d)) := by
    induction d with
    | zero => exact add
    | succ d ih => exact mapTwo Arithmetic.Program.Batch.extend (.refl _) ih
  have first := (mapOne .pred (leftField cmd)).eqTrans (predSucc .zero)
  exact (advanceTape e).eqTrans ((selectLive _ _ live).eqTrans
    ((Cert.Vault.Special.Mixed.selectZero _ _ first).eqTrans (pad 2)))

def blockTape (e : Proof Δ (.eq (tape k init (Block.tickets k rest) (Block.updatesAt decide) g i) labels))
    (q : Proof Δ (.eq (Block.queued k init rest decide g i) (Block.beginLink x z (pair .zero y))))
    (done : Proof Δ (Batch.Mixed.Linked.post k (Block.policyAt k init rest decide) g i (keyDot (note z)) (markDot (note z)) (Shelf.saved z) (Annotation.origin (note z))
    (levelAt z) (Shelf.first z) (Shelf.second z) (amountAt z) (historyA z) (historyB z))) :
    Proof Δ (.eq (tape k init (Block.tickets k rest) (Block.updatesAt decide) g (Ordinary.bump 4 i))
      (padLabels labels 7)) := by
  have cmds := Proof.conjLeft (Block.traceLink q)
  have first := advanceTriple e (.conjLeft cmds) q
  have left := pairTape first (.conjLeft (.conjRight cmds)) (.conjLeft done)
  have right := pairTape left (.conjLeft (.conjRight (.conjRight cmds))) (.conjLeft (.conjRight done))
  have ret := Proof.conjRight (Proof.conjRight done)
  exact (advancePlain right (.conjLeft (.conjRight (.conjRight (.conjRight cmds))))).eqTrans
    (fixed _ (mapOne Lists.size (.conjLeft (.conjRight (.conjRight ret)))))

def skipPair (step : Proof Δ (Batch.Mixed.pairResult k policy (SourceBudget.input k a) i))
    (old : Proof Δ (Records.holds k scanner a table
      (Batch.Mixed.now k policy (SourceBudget.input k a) i).log log shelf)) :
    Proof Δ (Records.holds k scanner a table
      (Batch.Mixed.now k policy (SourceBudget.input k a) (.unary .succ i)).log log shelf) := by
  let g := SourceBudget.input k a
  let src := Batch.Mixed.now k policy g i
  let b := debit src.board
  let u := Series.body k (header g).budget src.log b .zero 1
  have store := Store.growArchive u (Store.growArchive b (Proof.conjRight old))
  exact .conjIntro (.conjLeft old) (Store.relocate (.conjLeft (.conjRight (.conjRight step))) store)

def logAt (k : Nat) (init : Program 1) (rest decide : Program 3) (a i pc x log w : Term n) :=
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  let src := Batch.Mixed.now k pol g i
  let dst := Batch.Mixed.now k pol g (Ordinary.bump 2 i)
  serviceLog k (header g).budget log pc w x src dst

def recordsAt (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i table pc x log labels w shelf : Term n) :=
  Records.ready k init (Block.tickets k rest) (Block.updatesAt decide) scanner a
    (Ordinary.bump 4 i) table (logAt k init rest decide a i pc x log w)
    (Travel.snoc shelf .zero) (padLabels labels 7)

def records {next : Term n}
    (pre : Proof Δ (live k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next))
    (en : Proof Δ (TreeScan.enabled Replace.rule scanner x ctx)) :
    Proof Δ (recordsAt k init rest decide scanner a i table pc x log labels w shelf) := by
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  let src := Batch.Mixed.now k pol g i
  have old := Proof.conjLeft (Proof.conjLeft pre)
  have clock := Proof.conjRight (Proof.conjLeft old)
  have path := run pre en
  have step := Proof.conjLeft path
  have post := Proof.conjLeft (Proof.conjRight path)
  have sync := (Labels.padded 7 (Proof.conjLeft (Proof.conjRight clock))).eqTrans (postClock step post).symmEq
  have tapeEq := blockTape (Proof.conjLeft clock) (request pre en) post
  have one := Records.triple step (Proof.conjRight old)
  have two := skipPair (Proof.conjLeft post) one
  have three := Records.pairStep pc (Support.Check.Origin.colHole (firstArg x) (matrixAt x))
    (serviceFrame k src w x) (Proof.conjLeft (Proof.conjRight post)) two
  have ret := Proof.conjRight (Proof.conjRight post)
  exact .conjIntro (.conjIntro (.conjLeft ret) (.conjIntro tapeEq (.conjIntro sync (register pre en))))
    (.conjIntro (.conjLeft three)
      (Store.relocate (.conjLeft (.conjRight (.conjRight ret))) (.conjRight three)))

def recordsLaw (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i table pc x log labels w shelf ctx xs cs next : Term n) :=
  Formula.imp (live k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next)
    (.imp (TreeScan.enabled Replace.rule scanner x ctx)
      (recordsAt k init rest decide scanner a i table pc x log labels w shelf))

def recordsProof (a i table pc x log labels w shelf ctx xs cs next : Term n) :
    Proof Δ (recordsLaw k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next) := by
  let P := live k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next
  let E := TreeScan.enabled Replace.rule scanner x ctx
  have h : Proof (E :: P :: Δ) P := .logical (.premise (.succ .zero))
  exact .impIntro (.impIntro (records h (.logical (.premise .zero))))

def recordsInPRA (k : Nat) (init : Program 1) (rest decide scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (recordsLaw k init rest decide scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  exact recordsProof _ _ _ _ _ _ _ _ _ _ _ _ _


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
