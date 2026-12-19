import TimeTravelZF.BoundaryTableNestedLabelTape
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

def current (k : Nat) (init : Program 1) (emit decide : Program 3) (g i labels log : Term n) :=
  let pol := strategy k init emit decide
  Formula.conj (Inputs.passes (Batch.Mixed.check k pol) i g)
    (.conj (.eq (tape k init emit decide g i) labels)
      (aligned k (header g).budget labels log (Batch.Mixed.now k pol g i)))

def beginInPRA (k : Nat) (init : Program 1) (emit decide : Program 3) :
    Proof (n := 0) [] (.all (.conj (.eq (saved k init emit decide (.var 0) .zero) (.unary init (.var 0)))
      (current k init emit decide (.var 0) .zero (initial k (strategy k init emit decide) (.var 0)) .zero))) :=
  .allIntro (.conjIntro (rightField (Controller.start _ _ _ _ _))
    (.conjIntro (Inputs.empty _ _) (.conjIntro (startTape _ _ _ _ _)
      (.conjIntro (initializeSize _) (Safe.nil _ _ _ _ _)))))

def ordinary (old : Proof Δ (current k init emit decide g i labels log))
    (cmd : Proof Δ (.eq (Batch.Mixed.action k (strategy k init emit decide) g i) (Batch.Mixed.original t)))
    (ok : Proof Δ (Batch.standardGuard k (fst g) (Batch.Mixed.reg k (strategy k init emit decide) g i) t)) :
    let pol := strategy k init emit decide
    let new := extend labels (Batch.Mixed.now k pol g i).log (Batch.Mixed.now k pol g (.unary .succ i)).log
    Proof Δ (current k init emit decide g (.unary .succ i) new log) := by
  have done := accept (.conjLeft old) cmd ok
  exact .conjIntro (.conjLeft done) (.conjIntro (advancePlain (.conjLeft (.conjRight old)) cmd)
    (transition (.conjRight (.conjRight old)) (.conjRight (.conjRight done))))

def pairTape (e : Proof Δ (.eq (tape k init emit decide g i) labels))
    (cmd : Proof Δ (Batch.Mixed.atPair k (strategy k init emit decide) g i))
    (done : Proof Δ (Batch.Mixed.pairResult k (strategy k init emit decide) g i)) :
    Proof Δ (.eq (tape k init emit decide g (.unary .succ i)) (padLabels labels 2)) :=
  (advancePlain e cmd).eqTrans (double _ (doubleClock done))

def returnTape (e : Proof Δ (.eq (tape k init emit decide g i) labels))
    (cmd : Proof Δ (Batch.Mixed.atCall k (strategy k init emit decide) driver g i))
    (done : Proof Δ (Batch.Mixed.returned k (strategy k init emit decide) g i p b)) :
    Proof Δ (.eq (tape k init emit decide g (.unary .succ i)) labels) :=
  (advancePlain e cmd).eqTrans (fixed _ (mapOne Lists.size (.conjLeft (.conjRight (.conjRight done)))))

def blockTape (e : Proof Δ (.eq (tape k init (Block.tickets k rest) (Block.updatesAt decide) g i) labels))
    (q : Proof Δ (.eq (Block.queued k init rest decide g i) (Block.beginWith k g x p b (data w c y))))
    (done : Proof Δ (Batch.Mixed.finishedAt k (Block.policyAt k init rest decide) g i p b (.numeral 12))) :
    Proof Δ (.eq (tape k init (Block.tickets k rest) (Block.updatesAt decide) g (Ordinary.bump 4 i))
      (labelsAfter labels w c)) := by
  have cmds := Proof.conjLeft (Block.trace q)
  have first := advanceInsert e (.conjLeft cmds) q
  have left := pairTape first (.conjLeft (.conjRight cmds)) (.conjLeft done)
  have right := pairTape left (.conjLeft (.conjRight (.conjRight cmds))) (.conjLeft (.conjRight done))
  exact returnTape right (.conjLeft (.conjRight (.conjRight (.conjRight cmds))))
    (.conjLeft (.conjRight (.conjRight done)))

def before (k : Nat) (init : Program 1) (rest decide : Program 3) (a i x p b log labels w c y : Term n) :=
  let g := SourceBudget.input k a
  let src := Batch.Mixed.now k (Block.policyAt k init rest decide) g i
  Formula.conj (current k init (Block.tickets k rest) (Block.updatesAt decide) g i labels log)
    (.conj (.eq (Block.queued k init rest decide g i) (Block.beginWith k g x p b (data w c y)))
    (.conj (History.Insertion.allowed k src x)
    (.conj (Internal.lower (Frame.fuel src.board) (.numeral 3))
    (.conj (.eq src.grade .one)
    (.conj (ChoiceBatch.fresh k (header g).budget p b .zero src.log src.board 0)
    (.conj (Support.Check.Scope.oneArg (width k src.board) (Env.obj w) c)
      (prices (header g).budget c)))))))

def after (k : Nat) (init : Program 1) (rest decide : Program 3)
    (a i x p b table log pc labels w c y : Term n) :=
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  let src := Batch.Mixed.now k pol g i
  Formula.conj (Block.finished k init rest decide a i x p b table log pc labels w c (data w c y))
    (current k init (Block.tickets k rest) (Block.updatesAt decide) g (Ordinary.bump 4 i)
      (labelsAfter labels w c) (finalLog k pol g i log pc w c src))

def play (table pc : Term n) (pre : Proof Δ (before k init rest decide a i x p b log labels w c y)) :
    Proof Δ (after k init rest decide a i x p b table log pc labels w c y) := by
  have old := Proof.conjLeft pre
  have q := Proof.conjLeft (Proof.conjRight pre)
  have a₁ := Proof.conjRight (Proof.conjRight pre)
  have a₂ := Proof.conjRight a₁
  have a₃ := Proof.conjRight a₂
  have a₄ := Proof.conjRight a₃
  have a₅ := Proof.conjRight a₄
  have logOK := Proof.conjRight (Proof.conjRight old)
  have law := Block.proof (Δ := Δ) k init rest decide a i x p b table log pc labels w c (data w c y)
  have run := Proof.impElim (Proof.impElim law q) (.conjIntro (.conjLeft old)
    (.conjIntro (.conjLeft a₁) (.conjIntro (.conjLeft a₂) (.conjIntro (.conjLeft a₃) (.conjLeft a₄)))))
  have r := Proof.impElim (Proof.impElim run (.conjLeft a₅)) (.conjRight a₅)
  have done := Proof.impElim (Proof.impElim r (.conjLeft logOK)) (.conjRight logOK)
  have ticks := Proof.conjLeft done
  have ret := Proof.conjLeft (Proof.conjRight (Proof.conjRight ticks))
  exact .conjIntro done (.conjIntro (.conjLeft ret)
    (.conjIntro (blockTape (.conjLeft (.conjRight old)) q ticks)
      (.conjRight (.conjLeft (.conjRight done)))))

def playInPRA (k : Nat) (init : Program 1) (rest decide : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all
      (.imp (before k init rest decide (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 5)
        (.var 3) (.var 2) (.var 1) (.var 0))
        (after k init rest decide (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6)
        (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (play _ _ (.logical (.premise .zero)))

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
