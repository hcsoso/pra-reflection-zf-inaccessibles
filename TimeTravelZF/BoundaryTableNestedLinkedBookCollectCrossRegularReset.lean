import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossRegularRecover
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
namespace Vault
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
open Annotation (consEq)
open Store (frameOf)
open Reindex
namespace Refill
open Service.Regular.Refill
open Seal.Regular (goal memberFormula memberTree depsCtx stash question)
open Seal.Regular.Gate (firstRep)
open Path.Retain
open Service.Regular (candidate)
def relocateScan (eq : Proof Δ (.eq P p)) (old : Proof Δ (Scan.holds k labels tape p log shelf)) :
    Proof Δ (Scan.holds k labels tape P log shelf) := by
  apply Scan.build
  intro A j lt
  have e := PRA.under A eq
  exact Scan.retag (Paste.viewEq k e (mapTwo getDefault e (.refl _))) (.refl _) (.refl _) (.refl _) (.refl _)
    (Scan.read (PRA.under A old) lt)

def resetLaw (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3)
    (a i table log labels tape w shelf args vals certs f origin : Term n) :=
  let g := SourceBudget.input k a
  let pol := Left.policyAt k init other rest alternate fallback
  let r := Batch.Mixed.now k pol g (.unary .succ i)
  let dst := Batch.Mixed.now k pol g (.unary .succ (.unary .succ i))
  let z := selectedKey args certs f
  let output :=
    let X := firstRep (Annotation.frame (note z))
    let y := candidate k g args certs f
    let d := Env.get (savedXs z) .zero
    let c := Env.get (savedTrees shelf z) .zero
    let m := Service.Regular.Refill.payload k g args certs f
    Formula.conj (Scan.holds k labels tape dst.log log shelf)
      (Vault.checked k labels tape (snapshot k dst.log dst.board) (Seal.Regular.frame X y)
      depsCtx (stash d m) (pairTrees X y d c m))
  Formula.imp (Left.Dual.valid k init other rest alternate fallback scanner
      a i table log labels tape w shelf args vals certs f origin)
    (.imp (Vault.current k pol a i labels tape log shelf)
    (.imp (Transfer.Dest.regular (note z) (refAt (fst z)))
    (.imp (Service.Regular.membership labels (snapshot k r.log r.board)
      (candidate k g args certs f) (firstRep (Annotation.frame (note z)))
      (Service.Regular.Refill.payload k g args certs f))
    (.imp (.eq dst.log r.log)
    (.imp (.eq dst.board (Frame.refilled (header g).budget r.board (candidate k g args certs f))) output)))))

def resetProof (a i table log labels tape w shelf args vals certs f origin : Term n) :
    Proof Δ (resetLaw k init other rest alternate fallback scanner
      a i table log labels tape w shelf args vals certs f origin) := by
  let g := SourceBudget.input k a
  let pol := Left.policyAt k init other rest alternate fallback
  let dst := Batch.Mixed.now k pol g (.unary .succ (.unary .succ i))
  refine .impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.conjIntro ?_ ?_))))))
  · exact relocateScan (.logical (.premise (.succ .zero))) (.conjLeft (Vault.restoreTail
      (init := init) (other := other) (rest := rest) (alternate := alternate) (fallback := fallback)
      (scanner := scanner) (table := table) (w := w) (vals := vals) (origin := origin)
      (args := args) (certs := certs) (f := f) (i := i) (a := a)
      (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
          (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))))
  · exact recoverRows (k := k) (log := log) (dst := dst) (init := init) (other := other) (rest := rest)
      (alternate := alternate) (fallback := fallback) (scanner := scanner)
      (table := table) (w := w) (vals := vals) (origin := origin) (i := i) (a := a)
      (args := args) (certs := certs) (f := f)
      (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
      (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
      (.logical (.premise (.succ (.succ (.succ .zero)))))
      (.logical (.premise (.succ (.succ .zero))))
      (.logical (.premise (.succ .zero)))
      (.logical (.premise .zero))

def resetInPRA (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (resetLaw k init other rest alternate fallback scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  exact resetProof _ _ _ _ _ _ _ _ _ _ _ _ _
end Refill
end Vault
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
