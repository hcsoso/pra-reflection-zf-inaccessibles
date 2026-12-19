import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossMember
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

variable {tape : Term n}

def combine (z : Term n) (left : Proof Δ (archived k N table p U log (size log) y f x a))
    (right : Proof Δ (archived k N table p U log (size log) y g w b)) :
    let F := joinCode 9 f g
    let X := evidencePair x w
    Proof Δ (archived k N table p U log (size log) y F X (TreeScan.node (Cert.header F X y z) a b)) := by
  have L := Parametric.relabel (.refl _) (ProofTree.leftField 9 f g).symmEq (ProofTree.leftField 2 x w).symmEq left
  have R := Parametric.relabel (.refl _) (ProofTree.rightField 9 f g).symmEq (ProofTree.rightField 2 x w).symmEq right
  exact Parametric.make (.conjIntro (Nested.positive (by decide))
    (.conjIntro (.impIntro (PRA.under _ (.conjIntro (ProofTree.rebuild 2 x w) (.conjIntro L R))))
      (.conjIntro (inactive (by decide)) (inactive (by decide)))))

def packObject (z b : Term n) (self : Proof Δ (Travel.Agreement.agrees (snapshot k p U) t t))
    (body : Proof Δ (archived k N table p U log (size log) (Env.extended false y t) f x a)) :
    let F := tagTerm 10 f
    let X := tagTerm 3 (pair t x)
    Proof Δ (archived k N table p U log (size log) y F X (TreeScan.node (Cert.header F X y z) a b)) := by
  have e := (ProofTree.leftField (Δ := Δ) 3 t x).symmEq
  have H := Parametric.relabel (mapTwo (extendFrame false) (.refl y) e) (tailEq (.numeral 10) f).symmEq
    (ProofTree.rightField 3 t x).symmEq body
  exact Parametric.make (.conjIntro (Nested.positive (by decide)) (.conjIntro (inactive (by decide))
    (.conjIntro (.impIntro (PRA.under _ (.conjIntro (ProofTree.rebuild 3 t x)
      (.conjIntro (Occurrence.transport e e self) H)))) (inactive (by decide)))))



def target (f : Term n) := tagTerm 10 (targetJoin Seal.Back.roofFormula f)

def bundle (k : Nat) (N table p b log labels tape w f x c : Term n) :=
  Formula.conj (certified k N table p b log labels w f x c)
    (Seal.Tree.ok labels tape (size tape) (snapshot k p b) c)

def positiveValue (i j x : Term n) := tagTerm 3 (pair i (evidencePair (member j) x))

def assembled (k : Nat) (N table p b log labels tape w i j f x c : Term n) :=
  bundle k N table p b log labels tape w (target f) (positiveValue i j x)
    (Seal.Back.combinedTree w i f (member j) x c)

def assemble
    (self : Proof Δ (Travel.Agreement.agrees (snapshot k p b) i i))
    (leaf : Proof Δ (entry k N table p b log labels tape (Env.extended false w i) j))
    (matrix : Proof Δ (bundle k N table p b log labels tape (Env.extended false w i) f x c)) :
    Proof Δ (assembled k N table p b log labels tape w i j f x c) := by
  have l := Proof.conjLeft leaf
  have r := Proof.conjLeft matrix
  have tree := packObject (y := w) (f := targetJoin Seal.Back.roofFormula f) (x := evidencePair (member j) x) .zero .zero self (combine .zero (.conjLeft l) (.conjLeft r))
  have checks := Synthesis.combine (f := Seal.Back.roofFormula) (g := f)
    (x := evidencePair (member j) x) (y := Env.extended false w i) (z := .zero)
    (Proof.conjRight l) (Proof.conjRight r)
  exact .conjIntro (.conjIntro tree (.conjIntro (.conjIntro
    (Ledger.Physical.object (.conjLeft (.conjLeft checks)))
    (TreeCheck.object (.conjRight (.conjLeft checks)))) (Deep.object (.conjRight checks))))
    (Seal.Tree.object (Seal.Tree.combine (.conjRight leaf) (.conjRight matrix)))

def assembleLaw (k : Nat) (N table p b log labels tape w i j f x c : Term n) :=
  Formula.imp (Travel.Agreement.agrees (snapshot k p b) i i)
    (.imp (entry k N table p b log labels tape (Env.extended false w i) j)
    (.imp (bundle k N table p b log labels tape (Env.extended false w i) f x c)
      (assembled k N table p b log labels tape w i j f x c)))

def assembleInPRA (k : Nat) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (assembleLaw k (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  repeat apply Proof.impIntro
  exact assemble (.logical (.premise (.succ (.succ .zero))))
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
