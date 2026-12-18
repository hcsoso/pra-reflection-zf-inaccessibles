import TimeTravelZF.BoundaryTableNestedLinkedBookCollectPlay
import TimeTravelZF.BoundaryTablePageCollect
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

def response (k : Nat) (init : Program 1) (rest decide : Program 3)
    (a i pc x log w shelf ctx cs : Term n) :=
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  let src := Batch.Mixed.now k pol g i
  let z := ticket x ctx cs
  let o := pt w (firstArg x)
  let y := CollectRequest.packet g (Batch.Mixed.reg k pol g i) pc x w ctx cs log shelf
  Formula.conj (matchesRow (Batch.Mixed.now k pol g (.unary .succ i))
      (History.Insertion.issue k (header g) src o))
    (.conj (Batch.Mixed.Linked.post k pol g i (keyDot (note z)) (markDot (note z))
      (Shelf.saved z) (Annotation.origin (note z)) (levelAt z) (Shelf.first z)
      (Shelf.second z) (amountAt z) (historyA z) (historyB z))
    (.conj (.eq (Block.exitCode k init rest decide g i) (Block.endLink k pol g i o z y))
      (History.Insertion.allowed k src o)))

def request {next : Term n}
    (pre : Proof Δ (live k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next))
    (en : Proof Δ (TreeScan.enabled Replace.rule scanner x ctx)) :
    let g := SourceBudget.input k a
    let pol := Block.policyAt k init rest decide
    Proof Δ (.eq (Block.queued k init rest decide g i)
      (Block.beginLink (pt w (firstArg x)) (ticket x ctx cs)
        (CollectRequest.packet g (Batch.Mixed.reg k pol g i) pc x w ctx cs log shelf))) := by
  have nextEq := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjLeft pre)))
  have q := Proof.conjRight (Proof.conjRight (Proof.conjRight pre))
  exact q.eqTrans ((mapThree Prepare.router (.refl _) (.refl _) nextEq).eqTrans
    (Prepare.lowerCollect _ _ _ _ _ _ _ _ en))

def run {next : Term n}
    (pre : Proof Δ (live k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next))
    (en : Proof Δ (TreeScan.enabled Replace.rule scanner x ctx)) :
    Proof Δ (response k init rest decide a i pc x log w shelf ctx cs) := by
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  let src := Batch.Mixed.now k pol g i
  have ready := Proof.conjLeft pre
  have pass := Proof.conjLeft (Proof.conjLeft (Proof.conjLeft ready))
  have site := Proof.conjLeft (Proof.conjRight ready)
  have fuel := Proof.conjLeft (Proof.conjRight site)
  have env := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight site)))
  have grade := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight
    (Proof.conjRight (Proof.conjRight site)))))
  have keys := Proof.impElim (Proof.impElim (startProof a i table pc x log labels w shelf ctx xs cs next) pre) en
  have paid := Proof.conjRight (Proof.conjRight keys)
  have cap := Proof.conjLeft (Proof.conjRight (Proof.conjRight paid))
  have credit := extendBound cap (incBound (Denials.positive _))
  have hx : Proof Δ (inBoard k src.board (pt w (firstArg x))) := Env.everyIndex env _
  have levelBound := Capped.limitAt pass hx
  have ok : Proof Δ (History.Insertion.allowed k src (pt w (firstArg x))) :=
    .conjIntro (Ordinary.live fuel) (.conjIntro (Batch.chargedLive hx)
      (replaceBound (.refl _) (Frame.debitLevel hx).symmEq levelBound))
  have ops := Block.traceLink (request pre en)
  have step := Batch.Mixed.insertStep pass (.conjLeft (.conjLeft ops)) ok
  have trace := Batch.Mixed.Linked.play
    (.conjIntro pass (.conjIntro ok (.conjIntro (Pages.priced fuel) (.conjIntro grade (.conjLeft paid)))))
    (.conjLeft ops) credit
  exact .conjIntro (.conjRight step) (.conjIntro trace (.conjIntro (.conjRight ops) ok))

def archivedAt (k : Nat) (init : Program 1) (rest decide : Program 3) (a i w x : Term n) :=
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  let N := (header g).budget
  let src := Batch.Mixed.now k pol g i
  let mid := Batch.Mixed.now k pol g (.unary .succ i)
  let dst := Batch.Mixed.now k pol g (Ordinary.bump 2 i)
  Formula.conj (Support.stored N (fst (snapshot k dst.log dst.board)) (Pages.page k N dst)
    (Ordinary.bump 2 (width k (debit src.board))) (Ordinary.bump 2 (size src.log)) .one
    (Prefix.Check.body k (Pages.Collect.firstPage k N mid)))
    (Support.Check.read N (fst (snapshot k dst.log dst.board)) (Pages.page k N dst)
      (Ordinary.bump 2 (width k (debit src.board)))
      (Ordinary.bump 2 (size src.log)) .one (pt w (firstArg x)))

def runLaw (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i table pc x log labels w shelf ctx xs cs next : Term n) :=
  Formula.imp (live k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next)
    (.imp (TreeScan.enabled Replace.rule scanner x ctx)
    (.conj (passedAt k init rest decide a (Ordinary.bump 1 i))
    (.conj (passedAt k init rest decide a (Ordinary.bump 2 i))
    (.conj (passedAt k init rest decide a (Ordinary.bump 3 i))
    (.conj (passedAt k init rest decide a (Ordinary.bump 4 i))
    (.conj (archivedAt k init rest decide a i w x)
      (response k init rest decide a i pc x log w shelf ctx cs)))))))

def runProof (a i table pc x log labels w shelf ctx xs cs next : Term n) :
    Proof Δ (runLaw k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next) := by
  let P := live k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next
  let E := TreeScan.enabled Replace.rule scanner x ctx
  have h : Proof (E :: P :: Δ) P := .logical (.premise (.succ .zero))
  have en : Proof (E :: P :: Δ) E := .logical (.premise .zero)
  have out := run h en
  have trace := Proof.conjLeft (Proof.conjRight out)
  have four := Proof.conjLeft (Proof.conjRight (Proof.conjRight trace))
  have three := Inputs.previous four
  have two := Inputs.previous three
  have archived := Pages.Collect.stored (Proof.conjLeft trace) (Pages.Collect.draw (Proof.conjLeft out))
  have ok := Proof.conjRight (Proof.conjRight (Proof.conjRight out))
  have edge := Pages.Collect.extra (Proof.conjLeft out) (Proof.conjLeft (Proof.conjRight ok))
  have site := Proof.conjLeft (Proof.conjRight (Proof.conjLeft h))
  have room := Pages.Collect.room (Proof.conjLeft out) (Proof.conjLeft (Proof.conjRight site))
  have fuel := replaceBound (pageFuel k _).symmEq (.refl _) room
  have read := Support.Check.canonical (.conjIntro archived (.conjIntro fuel
    (.impIntro (PRA.under _ edge))))
  exact .impIntro (.impIntro (.conjIntro (Inputs.previous two)
    (.conjIntro two (.conjIntro three (.conjIntro four (.conjIntro (.conjIntro archived read) out))))))

def runInPRA (k : Nat) (init : Program 1) (rest decide scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (runLaw k init rest decide scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  exact runProof _ _ _ _ _ _ _ _ _ _ _ _ _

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
