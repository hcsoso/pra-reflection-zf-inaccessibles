import TimeTravelZF.BoundaryTableNestedLinkedTrace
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

def targetAt (x : Term n) :=
  Term.unary TriggerKeys.insertKey (pair (firstArg x) (pair (secondArg x) (bodyArg x)))

def keyAt (x ctx cs : Term n) := selectedKey ctx cs (targetAt x)

def funds (old : Proof Δ (Shelf.valid k N table p b log bound w ctx xs cs))
    (hit : Proof Δ (mem ctx (Exit.neg f))) :
    let z := selectedKey ctx cs f
    Proof Δ (.conj (ChoiceBatch.linked k N p b (keyDot (note z)) (markDot (note z)) (Shelf.saved z) (Annotation.origin (note z))
    (levelAt z) (Shelf.first z) (Shelf.second z) (amountAt z) (historyA z) (historyB z))
      (Internal.lower (amountAt z) (.unary .succ (required f)))) := by
  have ticket := Proof.conjRight (fromContext old hit)
  have same := Proof.conjLeft (Proof.conjRight (Proof.conjLeft ticket))
  have page := Proof.conjRight (Proof.conjRight (Proof.conjRight ticket))
  have paid := Nested.surplus (Proof.conjLeft (Shelf.select old hit))
  exact .conjIntro (.conjLeft (.conjRight page))
    (replaceBound (.refl _) (mapOne .succ (mapOne .succ (Proof.conjRight same))) paid)

def start (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i x table log labels w y shelf ctx xs cs : Term n) :=
  let g := SourceBudget.input k a
  let N := (header g).budget
  let src := Batch.Mixed.now k (Block.policyAt k init rest decide) g i
  let s := snapshot k src.log src.board
  let j := firstArg x
  let z := keyAt x ctx cs
  Formula.conj (Records.ready k init (Block.tickets k rest) (Block.updatesAt decide) scanner
      a i table log shelf labels)
    (.conj (.eq (Block.queued k init rest decide g i)
      (Block.beginLink (pt w j) z (Labels.data w (bodyArg x) y)))
    (.conj (Ordinary.entry src.board (Travel.Funding.depth x))
    (.conj (Internal.lower src.grade .one)
    (.conj (Env.live (width k src.board) (Env.obj w))
    (.conj (WidthScan.valid x (size (Env.obj w)))
    (.conj (TreeScan.enabled (Leaf.rule 18 Leaf.insertKeys) scanner x ctx)
    (.conj (Shelf.valid k N table src.log src.board log (size log) w ctx xs cs)
    (.conj (Ledger.Physical.aligned s ctx xs cs)
    (.conj (TreeCheck.aligned labels s ctx xs cs)
    (.conj (DiagonalRead.accepts (size (Env.obj w)) (joinCode 2 j (secondArg x)))
      (Internal.lower (.numeral k) (level k src.board (pt w j)))))))))))))

def paidAt (N z c : Term n) :=
  Formula.conj (Internal.lower (Merge.cap (trip N z)) (.unary .succ (required (leftHole c))))
    (Internal.lower (Merge.cap (trip N z)) (.unary .succ (required (rightHole c))))

def post (k : Nat) (init : Program 1) (rest decide : Program 3) (a i x w y ctx cs : Term n) :=
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  let src := Batch.Mixed.now k pol g i
  let z := keyAt x ctx cs
  let c := bodyArg x
  let o := pt w (firstArg x)
  Formula.conj (matchesRow (Batch.Mixed.now k pol g (.unary .succ i))
      (History.Insertion.issue k (header g) src o))
    (.conj (Batch.Mixed.Linked.post k pol g i (keyDot (note z)) (markDot (note z)) (Shelf.saved z) (Annotation.origin (note z))
    (levelAt z) (Shelf.first z) (Shelf.second z) (amountAt z) (historyA z) (historyB z))
    (.conj (.eq (Block.queued k init rest decide g (Ordinary.bump 4 i))
      (Block.endLink k pol g i o z (Labels.data w c y)))
    (.conj (endpoints k src o w (firstArg x) (secondArg x))
    (.conj (Active.budget (amountAt z) c) (paidAt (header g).budget z c)))))

def play (pre : Proof Δ (start k init rest decide scanner a i x table log labels w y shelf ctx xs cs)) :
    Proof Δ (post k init rest decide a i x w y ctx cs) := by
  let g := SourceBudget.input k a
  let z := keyAt x ctx cs
  have prev := Proof.conjLeft pre
  have h1 := Proof.conjRight pre
  have h2 := Proof.conjRight h1
  have h3 := Proof.conjRight h2
  have h4 := Proof.conjRight h3
  have h5 := Proof.conjRight h4
  have h6 := Proof.conjRight h5
  have h7 := Proof.conjRight h6
  have h8 := Proof.conjRight h7
  have h9 := Proof.conjRight h8
  have h10 := Proof.conjRight h9
  have fund := Proof.conjLeft h2
  have old := Proof.conjLeft h7
  have keys := scan (Proof.conjLeft h6) (Proof.conjLeft h5)
  have ends := Source.recover old (Proof.conjLeft h8) (Proof.conjLeft h9) (Proof.conjLeft h10) keys
  have link := funds old (Proof.conjRight (Proof.conjRight (Proof.conjRight keys)))
  have paid := Proof.conjRight link
  have rates := Active.budgetOf (.conjIntro (.conjLeft h4) (.conjLeft keys)) paid
  have credit := extendBound paid (incBound (Denials.positive _))
  have ops := Block.traceLink (Proof.conjLeft h1)
  have ok := allow fund ends (Proof.conjRight h10)
  have pass := Proof.conjLeft (Proof.conjLeft prev)
  have step := Batch.Mixed.insertStep pass (Proof.conjLeft (Proof.conjLeft ops)) ok
  have run := Batch.Mixed.Linked.play
    (.conjIntro pass (.conjIntro ok (.conjIntro (Pages.priced fund) (.conjIntro (.conjLeft h3) (.conjLeft link)))))
    (Proof.conjLeft ops) credit
  exact .conjIntro (.conjRight step) (.conjIntro run (.conjIntro (.conjRight ops)
    (.conjIntro ends (.conjIntro rates (.conjIntro (strictCap (header g).budget z (.conjLeft rates))
      (strictCap (header g).budget z (.conjLeft (.conjRight rates))))))))

def law (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i x table log labels w y shelf ctx xs cs : Term n) :=
  Formula.imp (start k init rest decide scanner a i x table log labels w y shelf ctx xs cs)
    (post k init rest decide a i x w y ctx cs)

def playInPRA (k : Nat) (init : Program 1) (rest decide scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (law k init rest decide scanner (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (play (.logical (.premise .zero)))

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
