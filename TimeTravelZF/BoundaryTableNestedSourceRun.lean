import TimeTravelZF.BoundaryTableNestedSourceInsert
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

open Separate

def price (old : Proof Δ (Shelf.valid k N table p b log bound w ctx xs cs))
    (hit : Proof Δ (mem ctx (Exit.neg f)))
    (limit : Proof Δ (Internal.lower N (amountAt (selectedKey ctx cs f)))) :
    Proof Δ (Internal.lower N (.unary .succ (required f))) := by
  have ticket := Proof.conjRight (fromContext old hit)
  have same := Proof.conjLeft (Proof.conjRight (Proof.conjLeft ticket))
  have paid := Nested.surplus (Proof.conjLeft (Shelf.select old hit))
  exact replaceBound (.refl _) (mapOne .succ (mapOne .succ (Proof.conjRight same)))
    (extendBound limit paid)

def request (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i x p b table log labels w y shelf ctx xs cs : Term n) :=
  let g := SourceBudget.input k a
  let N := (header g).budget
  let src := Batch.Mixed.now k (Block.policyAt k init rest decide) g i
  let s := snapshot k src.log src.board
  let j := firstArg x
  let l := secondArg x
  let c := bodyArg x
  let F := Term.unary TriggerKeys.insertKey (pair j (pair l c))
  Formula.conj (Records.ready k init (Block.tickets k rest) (Block.updatesAt decide) scanner
      a i table log shelf labels)
    (.conj (.eq (Block.queued k init rest decide g i) (Block.beginWith k g (pt w j) p b (Labels.data w c y)))
    (.conj (Ordinary.entry src.board (Travel.Funding.depth x))
    (.conj (.eq src.grade .one)
    (.conj (ChoiceBatch.fresh k N p b .zero src.log src.board 0)
    (.conj (Env.live (width k src.board) (Env.obj w))
    (.conj (.eq (Env.nums w) .zero)
    (.conj (WidthScan.valid x (size (Env.obj w)))
    (.conj (TreeScan.enabled (Leaf.rule 18 Leaf.insertKeys) scanner x ctx)
    (.conj (Shelf.valid k N table src.log src.board log (size log) w ctx xs cs)
    (.conj (Ledger.Physical.aligned s ctx xs cs)
    (.conj (TreeCheck.aligned labels s ctx xs cs)
    (.conj (DiagonalRead.accepts (size (Env.obj w)) (joinCode 2 j l))
    (.conj (Internal.lower (.numeral k) (level k src.board (pt w j)))
      (Internal.lower N (amountAt (selectedKey ctx cs F))))))))))))))))

def law (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i x p b table log pc labels w y shelf ctx xs cs : Term n) :=
  Formula.imp (request k init rest decide scanner a i x p b table log labels w y shelf ctx xs cs)
    (.conj (Active.result k init rest decide scanner a i (pt w (firstArg x)) p b table log pc labels w (bodyArg x) y shelf)
      (outputAt k (Block.policyAt k init rest decide) (SourceBudget.input k a) i p b table log pc w
        (bodyArg x) (firstArg x) (secondArg x)))

def run (a i x p b table log pc labels w y shelf ctx xs cs : Term n) : Proof Δ (law k init rest decide scanner a i x p b table log pc labels w y shelf ctx xs cs) := by
  refine .impIntro ?_
  have h₀ : Proof (request k init rest decide scanner a i x p b table log labels w y shelf ctx xs cs :: Δ)
      (request k init rest decide scanner a i x p b table log labels w y shelf ctx xs cs) := .logical (.premise .zero)
  have h1 := Proof.conjRight h₀
  have h2 := Proof.conjRight h1
  have h3 := Proof.conjRight h2
  have h4 := Proof.conjRight h3
  have h5 := Proof.conjRight h4
  have h6 := Proof.conjRight h5
  have h7 := Proof.conjRight h6
  have h8 := Proof.conjRight h7
  have h9 := Proof.conjRight h8
  have h10 := Proof.conjRight h9
  have h11 := Proof.conjRight h10
  have h12 := Proof.conjRight h11
  have h13 := Proof.conjRight h12
  have fund := Proof.conjLeft h2
  have old := Proof.conjLeft h9
  have keys := scan (Proof.conjLeft h8) (Proof.conjLeft h7)
  have ends := recover old (Proof.conjLeft h10) (Proof.conjLeft h11) (Proof.conjLeft h12) keys
  have paid := price old (.conjRight (.conjRight (.conjRight keys))) (.conjRight h13)
  refine Edges.execute pc ?_ (.conjLeft h6) ends
  exact .conjIntro (.conjLeft h₀) (.conjIntro (.conjLeft h1)
    (.conjIntro (allow fund ends (.conjLeft h13)) (.conjIntro (.conjLeft fund)
    (.conjIntro (Pages.priced fund) (.conjIntro (.conjLeft h3)
    (.conjIntro (.conjLeft h4) (.conjIntro (.conjIntro (.conjLeft h5) (.conjLeft keys)) paid)))))))

def runInPRA (k : Nat) (init : Program 1) (rest decide scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (law k init rest decide scanner (.var 14) (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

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
