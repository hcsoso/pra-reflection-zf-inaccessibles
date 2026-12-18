import TimeTravelZF.BoundaryTableNestedLinkedBookCollectLeastResolve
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
open Ledger.Minimum (question offerTree argument)
open Shelf (liveTree returnedTree)
variable {args certs origin : Term n} {fallback : Program 3}

def two (a b : Term n) := TreeScan.push a (TreeScan.push b .zero)

def clashRows (yes : Proof Δ (verified k labels N table p b (snapshot k p b) log bound w f x c))
    (no : Proof Δ (verified k labels N table p b (snapshot k p b) log bound w (Exit.neg f) y d)) :
    Proof Δ (Synthesis.ready k N table p b log bound w (two f (Exit.neg f)) (two x y) (two c d) labels) := by
  have pos := Proof.conjRight yes
  have neg := Proof.conjRight no
  exact .conjIntro (Shelf.insert (Shelf.insert (Shelf.empty _ _ _ _ _ _ _ _) (.conjLeft no)) (.conjLeft yes))
    (.conjIntro (.conjIntro
      (Ledger.Physical.add (Ledger.Physical.add (Ledger.Physical.empty _)
        (.conjLeft (.conjLeft neg))) (.conjLeft (.conjLeft pos)))
      (TreeCheck.add (TreeCheck.add (TreeCheck.empty _ _)
        (.conjRight (.conjLeft neg))) (.conjRight (.conjLeft pos))))
      (Deep.add (Deep.add Deep.empty (.conjRight neg)) (.conjRight pos)))

def formulas (A : Aux.F) : Term n := two (Ledger.Minimum.goal A) (Exit.neg (Ledger.Minimum.goal A))

def replies (x xs : Term n) :=
  two (argument (lhs x) (rhs (rhs x)) (Env.get xs (.unary .succ (lhs x)))) (hd xs)

def certificates (A : Aux.F) (t x c xs cs : Term n) :=
  let w := Ledger.Minimum.Reply.base (Annotation.frame t)
  let i := lhs x
  let no := Env.get xs (.unary .succ i)
  let d := rebuilt (question A) no (Ledger.Minimum.frame w i) (Cert.pointer (Env.get cs (.unary .succ i)))
  let cert := offerTree A w i (rhs (rhs x)) no (Ledger.Minimum.answer A w x (alignedTree A t x c)) d
  let dst := rebuilt (Ledger.Minimum.goal A) (hd xs) w (Cert.pointer (Env.get cs .zero))
  two cert dst

def restart (k : Nat) (A : Aux.F) (init : Program 1) (rest fallback : Program 3)
    (a i table log labels shelf args certs f : Term n) :=
  let N := (header (SourceBudget.input k a)).budget
  let z := selectedKey args certs f
  let x := ProofTree.Move.proofAt (liveTree k N args certs f)
  let w := Ledger.Minimum.Reply.base (Annotation.frame (note z))
  let trees := certificates A (note z) x (returnedTree k N args certs f) (savedXs z) (savedTrees shelf z)
  Synthesis.inputs k init rest fallback a (.unary .succ i) table log labels w shelf
    (formulas A) (replies x (savedXs z)) trees (Ledger.Minimum.goal A)

def fromResult (A : Aux.F) {hist : Term n}
    (res : Proof Δ (result k A init rest fallback a i table log labels shelf args certs f hist))
    (saved : Proof Δ (Deep.Saved.valid log shelf)) :
    Proof Δ (restart k A init rest fallback a i table log labels shelf args certs f) :=
  .conjIntro (clashRows (.conjRight (.conjRight res)) (.conjLeft (.conjRight res)))
    (.conjIntro saved (.conjIntro (memTail _ (memHead _ _)) (memHead _ _)))

def recover (A : Aux.F)
    (h : Proof Δ (Synthesis.outcome k init rest fallback scanner a i table log labels w shelf args certs f origin))
    (zero : Proof Δ (.eq (Annotation.left (note (selectedKey args certs f))) .zero))
    (gate : let z := selectedKey args certs f
            Proof Δ (Ledger.Minimum.Gate.matchesRow A (Shelf.source z) (Annotation.frame (note z)) (savedCtx z))) :
    Proof Δ (restart k A init rest fallback a i table log labels shelf args certs f) := by
  have saved := Proof.conjLeft (Proof.conjRight h)
  have pending := Proof.conjLeft (Proof.impElim (Proof.conjLeft (Proof.conjRight (Proof.conjRight h))) zero)
  have landed := Proof.conjLeft pending
  have info := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight landed)))
  have rows := Proof.conjLeft (Proof.conjRight info)
  have sent := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight pending)))
  have front := Ledger.Minimum.Reply.front (Proof.conjRight (Proof.conjLeft (Proof.conjRight h)))
  refine fromResult A (hist := .zero) (accept A .zero gate (.conjLeft sent)
    (.conjIntro (.conjRight sent) ((Deep.testEq _ _ _).symmEq.eqTrans front)) rows) (.conjLeft saved)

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
