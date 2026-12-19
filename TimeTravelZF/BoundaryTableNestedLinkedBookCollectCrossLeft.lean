import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossSecond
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
namespace Check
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
open Path.Retain
open Left (policyAt)
open Reindex
open Left
open Support.Check.Origin (insMatrix colMatrix colHole label)



def atPage
    (record : Proof Δ (Travel.slot (archive k p) i u))
    (cert : Proof Δ (archived k N table p (Env.get p i) log bound y f x c))
    (chk : Proof Δ (Cells.accepts (packetGuard k) u c)) :
    Proof Δ (tree k (snapshot k p (Env.get p i)) y f x c) := by
  have len := replaceBound (View.mappedSize _ _ _) (.refl _) (Grid.inside record)
  have hit := Inputs.available (g := p) (i := i) len
  have page := (Inputs.value record).symmEq.eqTrans ((Inputs.value
    (mappedSlot (pageReader k) .zero hit)).eqTrans (pageEq k _))
  exact Cells.replaceArchive (G := packetGuard k) (archive k p) (.conjIntro (.conjLeft cert)
    (Cells.change page (.refl _) chk))

def restoreSaved
    (pages : Proof Δ (.eq dst.log src.log))
    (board : Proof Δ (.eq dst.board (destination k src z x).board))
    (bank : let v := Annotation.frame (note z)
      Proof Δ (Bank.result k N src.log table src.board log labels tape (size tape)
        (Exit.key v) (bodyOf v) (argsOf v) (ProofTree.Context.resume (note z)) x c))
    (cells : Proof Δ (Cells.valid (packetGuard k) tape)) :
    Proof Δ (tree k (snapshot k dst.log dst.board) (positiveEnv x) (Left.matrixAt z)
      (positiveValue x) (positiveTree x)) := by
  have data := Proof.conjRight bank
  have sealedAt := Proof.conjLeft (Proof.conjLeft (Proof.conjLeft data))
  have ticket := Proof.conjRight (Proof.conjRight (Proof.conjRight sealedAt))
  have info := Proof.conjRight (Proof.conjRight (Proof.conjRight data))
  have cert := Proof.conjLeft (Proof.conjLeft (Proof.conjRight info))
  have old := atPage (Proof.conjLeft info) cert (Cells.fetch cells ticket)
  have env := Parametric.ownerEq cert
  have past := Parametric.relabel env.symmEq (.refl _) (.refl _) old
  exact moveBoard (Paste.viewEq k pages board) (Cells.restore (G := packetGuard k) _ _ _ _ _ _ past)

def combined (k : Nat) (policy : Program 3) (a i tape w args vals certs : Term n) :=
  Formula.conj (ReserveCheck.protectedAt k policy a i tape w args vals certs)
    (protectedAt k policy a i tape w args vals certs)

def continued (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3)
    (a i table log labels tape shelf args certs f origin : Term n) :=
  let g := SourceBudget.input k a
  let j := Term.unary .succ i
  let m := Term.unary .succ j
  let pol := policyAt k init (routeAt k other) rest (Queue.route k alternate) fallback
  let src := Batch.Mixed.now k pol g j
  let z := selectedKey args certs f
  let x := ProofTree.Move.proofAt (liveTree k (header g).budget args certs f)
  let c := returnedTree k (header g).budget args certs f
  let cs := Left.proofs k src z x c
  Formula.conj (renewed k init other rest alternate fallback scanner a i table log labels tape shelf args certs f origin)
    (combined k pol a m tape (positiveEnv x) (Left.formulas z) (Left.arguments k src z x c) cs)

def continueLeft
    (call : Proof Δ (Call.activeCall k init (routeAt k other) rest (Queue.route k alternate) fallback scanner
      a i table log labels w shelf args vals certs f origin))
    (zero : Proof Δ (.eq (Annotation.left (note (selectedKey args certs f))) .zero))
    (test : Proof Δ (.eq (Service.mode (note (selectedKey args certs f))) (.numeral 3)))
    (history : Proof Δ (Bind.before k (policyAt k init (routeAt k other) rest (Queue.route k alternate) fallback)
      a i table log labels tape args certs f))
    (checkedRows : Proof Δ (combined k (policyAt k init (routeAt k other) rest (Queue.route k alternate) fallback) a i tape w args vals certs)) :
    Proof Δ (continued k init other rest alternate fallback scanner a i table log labels tape shelf args certs f origin) := by
  let g := SourceBudget.input k a
  let j := Term.unary .succ i
  let next := Queue.route k alternate
  let pol := policyAt k init (routeAt k other) rest next fallback
  let src := Batch.Mixed.now k pol g j
  let dst := Batch.Mixed.now k pol g (.unary .succ j)
  let z := selectedKey args certs f
  let x := ProofTree.Move.proofAt (liveTree k (header g).budget args certs f)
  let c := returnedTree k (header g).budget args certs f
  have prior := Proof.conjLeft checkedRows
  have rows := Proof.conjLeft prior
  have checks := Proof.conjRight checkedRows
  have cells := Proof.conjRight checks
  have arrival := Left.drive call zero test history rows
  have bank := Proof.conjRight (Proof.conjRight (Proof.conjLeft arrival))
  have eqs := Proof.conjRight (Proof.conjRight (Proof.conjLeft (Proof.conjRight arrival)))
  have yes := restoreSaved (src := src) (dst := dst) (z := z) (x := x) (c := c)
    (Proof.conjLeft eqs) (Proof.conjLeft (Proof.conjRight eqs)) bank cells
  have no := secondReturn call zero test history (.conjLeft checks) rows
  have guard := ReserveCheck.continueLeft call zero test history prior
  exact .conjIntro (.conjLeft guard) (.conjIntro (.conjRight guard)
    (.conjIntro (insert (insert (empty k _ _) no) yes) cells))

def continueLaw (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3)
    (a i table log labels tape w shelf args vals certs f origin : Term n) :=
  let pol := policyAt k init (routeAt k other) rest (Queue.route k alternate) fallback
  Formula.imp (Call.activeCall k init (routeAt k other) rest (Queue.route k alternate) fallback scanner
      a i table log labels w shelf args vals certs f origin)
    (.imp (.eq (Annotation.left (note (selectedKey args certs f))) .zero)
      (.imp (.eq (Service.mode (note (selectedKey args certs f))) (.numeral 3))
        (.imp (Bind.before k pol a i table log labels tape args certs f)
          (.imp (combined k pol a i tape w args vals certs)
            (continued k init other rest alternate fallback scanner a i table log labels tape shelf args certs f origin)))))

def continueInPRA (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (continueLaw k init other rest alternate fallback scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  iterate 5 apply Proof.impIntro
  exact continueLeft (n := 13) (k := k) (init := init) (other := other) (rest := rest) (alternate := alternate)
    (fallback := fallback) (table := .var 10) (log := .var 9) (labels := .var 8) (tape := .var 7)
    (a := .var 12) (i := .var 11) (args := .var 4) (certs := .var 2) (f := .var 1) (w := .var 6) (vals := .var 3) (origin := .var 0) (scanner := scanner) (shelf := .var 5)
    (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ (.succ .zero))))) (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero))


end Check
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
