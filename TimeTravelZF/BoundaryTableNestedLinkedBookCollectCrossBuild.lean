import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossRebuild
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
namespace Answer
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair
open Support.Check (rep)
open Collection.Service (modeCode modeEq)
variable {args vals certs origin : Term n} {other alternate : Program 3}
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
open Shelf (liveTree returnedTree)
open Support.Check.Scope (argsOf bodyOf)
open Support.Check (chosen)
variable {tape : Term n} {ρ : Program 2}
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (returned)

def roofGuard (k : Nat) (labels tape s u y ps : Term n)
    (flag : Proof Δ (.eq (Ledger.flagAt s j) .one)) :
    let v := Env.extended false (receiverAt u j ps) y
    Proof Δ (MobilePair.Tree.ok k labels tape (size tape) s (Depth.atom v Seal.Back.roofFormula (member j))) := by
  let w := receiverAt u j ps
  let v := Env.extended false w y
  have obj := Proof.conjLeft (Env.unpack (Proof.refl (Δ := Δ) w))
  have pt := (Env.readMap obj .one).eqTrans ((Env.next _ _ .zero).eqTrans (Env.first _ _))
  have right := (shiftPoint w y .one).eqTrans pt
  have dest := (mapTwo getDefault (Proof.refl (Δ := Δ) (Env.obj v))
    (ProofTree.rightField 1 .zero (.numeral 2))).eqTrans right
  have eq := (mapOne .leftCode (mapTwo getDefault (.refl (dots s)) dest)).eqTrans flag
  refine MobilePair.Tree.make _ _ (.conjIntro ?_ (.conjIntro (inactive (by decide))
    (.conjIntro (inactive (by decide)) (inactive (by decide)))))
  exact .impIntro (.impIntro (.absurd (.impElim (.succNotZero .zero)
    ((PRA.under _ (PRA.under _ eq.symmEq)).eqTrans assumeEq))))

def guardedPair
    (left : Proof Δ (MobilePair.Tree.ok k labels tape bound s a))
    (right : Proof Δ (MobilePair.Tree.ok k labels tape bound s b)) :
    Proof Δ (MobilePair.Tree.ok k labels tape bound s
      (TreeScan.node (Cert.header (joinCode 9 f g) x y z) a b)) :=
  MobilePair.Tree.make _ _ (.conjIntro (inactive (i := 9) (j := 1) (by decide))
    (.conjIntro (.impIntro (PRA.under _ (.conjIntro left right)))
      (.conjIntro (inactive (by decide)) (inactive (by decide)))))

def guardedObject (old : Proof Δ (MobilePair.Tree.ok k labels tape bound s a)) :
    Proof Δ (MobilePair.Tree.ok k labels tape bound s
      (TreeScan.node (Cert.header (tagTerm 10 f) x y z) a .zero)) :=
  MobilePair.Tree.make _ _ (.conjIntro (inactive (i := 10) (j := 1) (by decide))
    (.conjIntro (inactive (by decide)) (.conjIntro (.impIntro (PRA.under _ old)) (inactive (by decide)))))

def affirmative (k : Nat) (N table p b log labels tape w i j f x c : Term n) :=
  mobile k N table p b log labels tape w (target f) (positiveValue i j x)
    (Seal.Back.combinedTree w i f (member j) x c)

def build
    (self : Proof Δ (Travel.Agreement.agrees (snapshot k p b) y y))
    (edge : Proof Δ (boundedEdge (snapshot k p b) y j))
    (flag : Proof Δ (.eq (Ledger.flagAt (snapshot k p b) j) .one))
    (old : Proof Δ (mobile k N table p b log labels tape (Env.extended false (receiverAt u j xs) y) f x c)) :
    Proof Δ (affirmative k N table p b log labels tape (receiverAt u j xs) y j f x c) := by
  let w := receiverAt u j xs
  have l := Proof.conjLeft (introduce N table log labels tape u xs edge flag)
  have r := Proof.conjLeft old
  have tree := packObject (y := w) (f := targetJoin Seal.Back.roofFormula f) (x := evidencePair (member j) x)
    .zero .zero self (combine .zero (.conjLeft l) (.conjLeft r))
  have checks := Synthesis.combine (f := Seal.Back.roofFormula) (g := f)
    (x := evidencePair (member j) x) (y := Env.extended false w y) (z := .zero)
    (Proof.conjRight l) (Proof.conjRight r)
  exact .conjIntro (.conjIntro tree (.conjIntro (.conjIntro
    (Ledger.Physical.object (.conjLeft (.conjLeft checks)))
    (TreeCheck.object (.conjRight (.conjLeft checks)))) (Deep.object (.conjRight checks))))
    (guardedObject (guardedPair (roofGuard k labels tape _ u y xs flag) (.conjRight old)))

def buildLaw (k : Nat) (N table p b log labels tape u j xs y f x c : Term n) :=
  Formula.imp (Travel.Agreement.agrees (snapshot k p b) y y)
    (.imp (boundedEdge (snapshot k p b) y j)
    (.imp (.eq (Ledger.flagAt (snapshot k p b) j) .one)
    (.imp (mobile k N table p b log labels tape (Env.extended false (receiverAt u j xs) y) f x c)
      (affirmative k N table p b log labels tape (receiverAt u j xs) y j f x c))))

def buildInPRA (k : Nat) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (buildLaw k (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))))) := by
  repeat apply Proof.allIntro
  repeat apply Proof.impIntro
  exact build (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

end Answer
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
