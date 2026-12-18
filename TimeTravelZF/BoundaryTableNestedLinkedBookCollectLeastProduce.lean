import TimeTravelZF.BoundaryTableNestedLinkedBookCollectLeastTicket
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

namespace Service
namespace Least
namespace Initial
open Ledger.Minimum (savedFrame question)
open Reindex

def pairData (k : Nat) (N p b x z u a d : Term n) :=
  Formula.conj (ChoiceBatch.linked k N p b x z u x .zero a d N (Grid.indices x) (Grid.indices z))
    (.conj (.eq (width k u) (.unary .succ x))
      (.conj (.eq z (.unary .succ x)) (.conj (.eq d (.unary .succ a))
        (.conj (.eq (Command.pointer u) .zero) (Color.Checked.diagonal (snapshot k p b))))))

def needed (k : Nat) (A : Aux.F) (N table p b log w j xs cs x z u a d : Term n) :=
  Formula.conj (pairData k N p b x z u a d)
    (.conj (Env.live x (Env.obj (savedFrame j w)))
      (.conj (DiagonalRead.accepts (size (Env.obj (savedFrame j w))) (question A))
        (.conj (Internal.lower N (required (Ledger.Minimum.goal A)))
          (Shelf.valid k N table p b log (size log) (Ledger.Minimum.frame w j)
            (Ledger.Minimum.contextAt A j) xs cs))))

def produced (k : Nat) (A : Aux.F) (N table p b log labels w j xs cs x z u a d : Term n) :=
  let y := savedFrame j w
  let ctx := Ledger.Minimum.contextAt A j
  let F := question A
  let t := memo k N x z u a d y xs
  let r := reference log F ctx .zero .zero
  let next := newLog k N x z u a d log y xs F ctx
  let c := cert k N x z u a d log y xs F ctx
  let v := token x z y xs
  let l := Term.unary .succ j
  Formula.conj (.eq (Annotation.left t) .zero)
    (.conj (Ledger.Minimum.Gate.matchesRow A (Links.sourceF r) (Annotation.frame t) (Links.context r))
      (Synthesis.ready k N table p b next (size next) (Ledger.Minimum.frame w l)
        (Ledger.Minimum.contextAt A l) (Travel.snoc xs v) (enlarged A w j l cs v c) labels))

def produce (A : Aux.F) (labels : Term n)
    (h : Proof Δ (needed k A N table p b log w j xs cs x z u a d)) :
    Proof Δ (produced k A N table p b log labels w j xs cs x z u a d) := by
  let y := savedFrame j w
  let ctx := Ledger.Minimum.contextAt A j
  let t := memo k N x z u a d y xs
  let r := reference log (question A) ctx .zero .zero
  have data := Proof.conjLeft h
  have info := Proof.conjRight h
  have dims := Proof.conjRight data
  have times := Proof.conjRight (Proof.conjRight dims)
  have last := Proof.conjRight times
  have paid := Proof.conjRight (Proof.conjRight info)
  have fresh := callable table log y xs ctx (ChoiceBatch.unpack (.conjLeft data)) (.conjLeft dims)
    (.conjLeft (.conjRight dims)) (.conjLeft times) (.conjLeft last) (.conjRight last)
    (.conjLeft info) (.conjLeft (.conjRight info)) (budgetAt A (.conjLeft paid))
  have old := asEntry fresh
  have eq := Ledger.Minimum.savedEnv (Δ := Δ) j w
  have ownerEq := Proof.conjRight old
  have align : Proof Δ (equalEnv (Ledger.Minimum.frame w j) (owner (cert k N x z u a d log y xs (question A) ctx))) :=
    .conjIntro ((Proof.conjLeft eq).symmEq.eqTrans (.conjLeft ownerEq))
      ((Proof.conjRight eq).symmEq.eqTrans (.conjRight ownerEq))
  have le := replaceBound (Travel.Birth.length (Δ := Δ) log (Links.target t r)).symmEq (.refl _)
    (withinNext (withinSelf _))
  have prior := Shelf.increase le (Shelf.extendLog (Links.target t r) (Proof.conjRight paid))
  have gate := gateAt (Δ := Δ) A j w log x z x (Birth.roof a N (Grid.indices x))
    (Birth.roof d N (Grid.indices z)) (Prefix.Check.body k u) (Birth.roof a N (Grid.indices x)) xs
  exact .conjIntro (.conjLeft gate) (.conjIntro (.conjRight gate)
    (ready A labels (advance A (.unary .succ j) prior (.conjIntro (.conjLeft old) align))))

def produceLaw (k : Nat) (A : Aux.F) (N table p b log labels w j xs cs x z u a d : Term n) :=
  Formula.imp (needed k A N table p b log w j xs cs x z u a d) (produced k A N table p b log labels w j xs cs x z u a d)

def produceInPRA (k : Nat) (A : Aux.F) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (produceLaw k A (.var 14) (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (produce A _ (.logical (.premise .zero)))

end Initial
end Least
end Service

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
