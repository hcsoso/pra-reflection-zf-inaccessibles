import TimeTravelZF.BoundaryTableNestedLinkedBookCollectService
import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossPage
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

namespace Cross
open Support.Check (rep)
open Pages (dotAt)

def prior (w : Term n) := Term.unary .pred (rep w)
def tick (w : Term n) := Term.unary .pred (Exit.key w)

def saved (k : Nat) (N b w : Term n) :=
  Formula.conj (.eq (rep w) (.unary .succ (prior w)))
    (.conj (Internal.lower (Frame.fuel b) .one)
      (roofs k N b (Support.Check.chosen w) (prior w) (rep w) (tick w)))

def adjustDot (er : Proof Δ (.eq i r)) (eh : Proof Δ (.eq j h))
    (old : Proof Δ (dotAt k b N (.numeral k) r h .one)) :
    Proof Δ (dotAt k b N (.numeral k) i j .one) :=
  (mapTwo (Machine.ordinary k) (.refl _) er).eqTrans
    (old.eqTrans (mapOne .succ (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _)
      (mapTwo .pairCode eh.symmEq (mapTwo .pairCode (.refl _) (mapOne Lists.indices er.symmEq)))))))

def adjust (ex : Proof Δ (.eq y x)) (er : Proof Δ (.eq i r))
    (eq : Proof Δ (.eq j q)) (eh : Proof Δ (.eq t h))
    (old : Proof Δ (roofs k N b x r q h)) :
    Proof Δ (roofs k N b y i j t) := by
  have tail := Proof.conjRight old
  have more := Proof.conjRight tail
  have rows := Proof.conjRight more
  exact .conjIntro (replaceBound (.refl _) (mapOne .succ ex.symmEq) (.conjLeft old))
    (.conjIntro (adjustDot er eh (.conjLeft tail)) (.conjIntro (adjustDot eq (mapOne .succ eh) (.conjLeft more))
      (.conjIntro ((mapTwo Lists.member (.refl _) (mapTwo .pairCode er eq)).eqTrans (.conjLeft rows))
        ((mapTwo Lists.member (.refl _) (mapTwo .pairCode ex er)).eqTrans (.conjRight rows)))))

def changeFrame (eq : Proof Δ (.eq t w)) (old : Proof Δ (saved k N b w)) :
    Proof Δ (saved k N b t) := by
  have obj := mapOne .leftCode (mapOne bindings eq)
  have arg := mapOne .leftCode (mapOne .rightCode (mapOne .pred (mapOne .leftCode eq)))
  have ex := mapTwo getDefault (mapOne .rightCode (mapOne .pred obj)) arg
  have repEq := mapOne .leftCode (mapOne .pred obj)
  have keyEq := mapOne .leftCode (mapOne .rightCode eq)
  have tail := Proof.conjRight old
  exact .conjIntro (repEq.eqTrans ((Proof.conjLeft old).eqTrans (mapOne .succ (mapOne .pred repEq.symmEq))))
    (.conjIntro (.conjLeft tail) (adjust ex (mapOne .pred repEq) repEq (mapOne .pred keyEq) (.conjRight tail)))

def board (eq : Proof Δ (.eq B b)) (old : Proof Δ (saved k N b w)) :
    Proof Δ (saved k N B w) := by
  have fuel := mapOne .leftCode (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode eq)))
  exact .conjIntro (.conjLeft old)
    (.conjIntro (replaceBound fuel.symmEq (.refl _) (.conjLeft (.conjRight old)))
      (moveBoard eq (.conjRight (.conjRight old))))

def reserve (k : Nat) (init : Program 1) (rest decide : Program 3) (a i w x : Term n) :=
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  let src := Batch.Mixed.now k pol g i
  let dst := Batch.Mixed.now k pol g (Ordinary.bump 2 i)
  saved k (header g).budget (Pages.Collect.firstPage k (header g).budget dst) (serviceFrame k src w x)

def atIssue {next : Term n}
    (pre : Proof Δ (live k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next))
    (en : Proof Δ (TreeScan.enabled Replace.rule scanner x ctx)) :
    Proof Δ (reserve k init rest decide a i w x) := by
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  let src := Batch.Mixed.now k pol g i
  let v := Ordinary.bump 2 (width k src.board)
  let j := firstArg x
  let c := matrixAt x
  let h := Ordinary.bump 2 (size src.log)
  have path := Collection.run pre en
  have step := Proof.conjLeft path
  have pair₀ := Proof.conjLeft (Proof.conjLeft (Proof.conjRight path))
  have ready := Proof.conjLeft pre
  have site := Proof.conjLeft (Proof.conjRight ready)
  have env := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight site)))
  have hx : Proof Δ (inBoard k src.board (pt w j)) := Env.everyIndex env _
  have pass := Proof.conjLeft (Proof.conjLeft (Proof.conjLeft ready))
  have cap := Capped.limitAt pass hx
  have hi := replaceBound (.refl _) (Frame.debitLevel hx).symmEq cap
  have top := topAnchor (Launch.readRoot (Δ := Δ) k (.unary (SourceBudget.fuel k) a) a).height
    (Batch.chargedLive hx) hi
  have data := birth step (Batch.chargedLive hx) hi (.conjRight top)
  have stored := retained pair₀ data
  have fuel := remaining pair₀ (Pages.Collect.room step (.conjLeft (.conjRight site)))
  have er := Support.Check.savedRep (Δ := Δ) w v (tagTerm 5 (pair j c)) h
  have ek := savedKey (Δ := Δ) w v (tagTerm 5 (pair j c)) h
  have eh := (mapOne .pred ek).eqTrans (predSucc (.unary .succ (size src.log)))
  have ew := mapOne .succ (Frame.debitWidth (Δ := Δ) k src.board)
  have ep := (mapOne .pred er).eqTrans (predSucc (.unary .succ (width k src.board)))
  exact .conjIntro (er.eqTrans (mapOne .succ ep.symmEq)) (.conjIntro fuel
    (adjust (Support.Check.savedChoice w v h j c) (ep.eqTrans ew.symmEq)
      (er.eqTrans (mapOne .succ ew.symmEq)) eh stored))

def issueLaw (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i table pc x log labels w shelf ctx xs cs next : Term n) :=
  Formula.imp (live k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next)
    (.imp (TreeScan.enabled Replace.rule scanner x ctx) (reserve k init rest decide a i w x))

def issueInPRA (k : Nat) (init : Program 1) (rest decide scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (issueLaw k init rest decide scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro (atIssue (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))

end Cross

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
