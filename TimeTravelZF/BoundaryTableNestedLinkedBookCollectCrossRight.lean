import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossCells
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


namespace Issue

def pay (ok : Proof Δ (tree k (snapshot k p b) y f x c)) :
    Proof Δ (tree k (Preserve.paid k p b) y f x c) := by
  refine Cells.carry (G := packetGuard k) ?_ ok
  rw [Preserve.riseSnapshot,Preserve.risePaid]
  exact Preserve.debitDirected _ _ _

def draw (N d a flag e : Term n) (ok : Proof Δ (tree k (snapshot k p b) y f x c)) :
    Proof Δ (tree k (Preserve.current k N p b d a flag e) y f x c) := by
  refine Cells.carry (G := packetGuard k) ?_ ok
  rw [Preserve.riseSnapshot,Preserve.riseCurrent]
  exact Preserve.directed _ _ _ _ _ _ _ _

def save (N : Term n) (old : Proof Δ (Cells.valid (packetGuard k) tape))
    (yes : Proof Δ (tree k (snapshot k p b) (Env.extended false w (lhs x))
      (insMatrix F) (lhs (rhs (rhs x))) (lhs (rhs (lhs c))))) :
    Proof Δ (Cells.valid (packetGuard k) (Ticket.pairTape k N p (debit b) tape w x c F)) := by
  have first := draw N .zero .zero .one (.binary (Machine.upperEdges k) (debit b) .zero) (pay yes)
  exact Cells.store (G := packetGuard k) (lhs x) (Facts.pt w .zero) _ (Cells.blank old) first

def denialAtAny (t : Term n) (old : Proof Δ (tree k s y (Exit.neg f) x c)) :
    Proof Δ (tree k t y (Exit.neg f) x c) := by
  have row := take (Parametric.active old)
  have tag := headEq (Δ := Δ) (.numeral 8) f
  refine Parametric.changeCert (Proof.conjLeft old) (Parametric.make (.conjIntro (give _ _ row)
    (.conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.impIntro ?_)))))
  · exact .absurd (.impElim (Anchor.distinct 8 9 (by decide)) ((PRA.under _ tag.symmEq).eqTrans assumeEq))
  · exact .absurd (.impElim (Anchor.distinct 8 10 (by decide)) ((PRA.under _ tag.symmEq).eqTrans assumeEq))
  · exact .absurd (.impElim (Anchor.distinct 8 11 (by decide)) ((PRA.under _ tag.symmEq).eqTrans assumeEq))

def literal (k : Nat) (s y m : Term n) :
    Proof Δ (tree k s y literalCode m (Depth.atom y literalCode m)) :=
  Parametric.make (.conjIntro ((packetGuard k).positive (by decide))
    (.conjIntro (ProofTree.inactive (by decide)) (.conjIntro (ProofTree.inactive (by decide))
      (ProofTree.inactive (by decide)))))

def split (old : Proof Δ (tree k s w (joinCode 9 f g) x c)) :
    Proof Δ (.conj (tree k s w f (lhs x) (lhs c)) (tree k s w g (rhs x) (rhs c))) := by
  have kids := Proof.conjRight (Parametric.split old)
  exact .conjIntro (Parametric.relabel (.refl _) (pairFields.left _ _) (.refl _) (.conjLeft kids))
    (Parametric.relabel (.refl _) (pairFields.right _ _) (.refl _) (.conjRight kids))

def publish (t : Term n)
    (safe : Proof Δ (Safe.insertion true N (snapshot k p b) labels (note z) (refAt (fst z))))
    (old : Proof Δ (tree k (snapshot k p b) (ProofTree.Context.resume (note z)) (source z) x c))
    (cells : Proof Δ (Cells.valid (packetGuard k) tape)) :
    let w := ProofTree.Context.resume (note z)
    let v := Env.extended false w (lhs x)
    let F := bodyOf (Annotation.frame (note z))
    let m := pairProof k N p (debit b) (lhs x) (Facts.pt w .zero) (pair (lhs (rhs (rhs x))) (lhs (rhs (lhs c))))
    Proof Δ (.conj (rows k t v (Service.Least.two literalCode (Exit.neg literalCode))
      (Service.Least.two m (rhs (rhs (rhs x))))
      (Service.Least.two (Depth.atom v literalCode m) (rhs (rhs (lhs c)))))
      (Cells.valid (packetGuard k) (Ticket.pairTape k N p (debit b) tape w x c F))) := by
  have data := Proof.conjRight (Proof.conjRight safe)
  have same := Proof.conjLeft (Proof.conjLeft (Proof.conjRight data))
  have obj := Parametric.object (Parametric.relabel (.refl _) same (.refl _) old)
  have rest := Proof.conjRight (split (Proof.conjRight (Proof.conjRight obj)))
  have kids := split rest
  exact .conjIntro (insert (insert (empty k _ _) (denialAtAny t (.conjRight kids))) (literal k _ _ _))
    (save N cells (.conjLeft kids))

end Issue

def protectedAt (k : Nat) (policy : Program 3) (a i tape w args vals certs : Term n) :=
  Formula.conj (current k policy a i w args vals certs) (Cells.valid (packetGuard k) tape)


def issuedCall (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3)
    (a i table log labels tape shelf args certs f origin : Term n) :=
  let g := SourceBudget.input k a
  let j := Term.unary .succ i
  let N := (header g).budget
  let reply := Queue.route k alternate
  let pol := policyAt k init (routeAt k other) rest reply fallback
  let src := Batch.Mixed.now k pol g j
  let w := ProofTree.Context.resume (note (selectedKey args certs f))
  let x := ProofTree.Move.proofAt (liveTree k N args certs f)
  let c := returnedTree k N args certs f
  let m := pairProof k N src.log (debit src.board) (lhs x) (Facts.pt w .zero) (pair (lhs (rhs (rhs x))) (lhs (rhs (lhs c))))
  let v := Env.extended false w (lhs x)
  let pos := Depth.atom v literalCode m
  let F := bodyOf (Annotation.frame (note (selectedKey args certs f)))
  let more := Ticket.pairTape k N src.log (debit src.board) tape w x c F
  Formula.conj (Bind.successor k init (onThree (emitTripAt k) other) rest
    (onThree (Queue.program k) alternate) fallback scanner a i table log labels tape shelf args certs f origin)
    (protectedAt k pol a (.unary .succ j) more v
      (Service.Least.two literalCode (Exit.neg literalCode))
      (Service.Least.two m (rhs (rhs (rhs x)))) (Service.Least.two pos (rhs (rhs (lhs c)))))

def continueRight
    (call : Proof Δ (Call.activeCall k init (routeAt k other) rest (Queue.route k alternate) fallback scanner
      a i table log labels w shelf args vals certs f origin))
    (zero : Proof Δ (.eq (Annotation.left (note (selectedKey args certs f))) .zero))
    (test : Proof Δ (.eq (Service.mode (note (selectedKey args certs f))) (.numeral 4)))
    (history : Proof Δ (Bind.before k (policyAt k init (routeAt k other) rest (Queue.route k alternate) fallback)
      a i table log labels tape args certs f))
    (checkedRows : Proof Δ (protectedAt k (policyAt k init (routeAt k other) rest (Queue.route k alternate) fallback) a i tape w args vals certs)) :
    Proof Δ (issuedCall k init other rest alternate fallback scanner a i table log labels tape shelf args certs f origin) := by
  let g := SourceBudget.input k a
  let j := Term.unary .succ i
  let next := Queue.route k alternate
  let pol := policyAt k init (routeAt k other) rest next fallback
  let src := Batch.Mixed.now k pol g j
  let dst := Batch.Mixed.now k pol g (.unary .succ j)
  let z := selectedKey args certs f
  let x := ProofTree.Move.proofAt (liveTree k (header g).budget args certs f)
  let c := returnedTree k (header g).budget args certs f
  have rows := Proof.conjLeft checkedRows
  have cells := Proof.conjRight checkedRows
  have data := Proof.conjRight (Proof.conjRight (Proof.conjRight call))
  have pending := Proof.conjLeft (Proof.impElim (Proof.conjLeft data) zero)
  have routes := Proof.conjRight (Proof.conjRight pending)
  have safe := modeFour (Proof.conjLeft routes) test
  have old := firstReturn call zero rows
  have result := Issue.publish (z := z) (x := x) (c := c) (snapshot k dst.log dst.board) safe old cells
  exact .conjIntro (Bind.sustain (other := onThree (emitTripAt k) other)
    (alternate := onThree (Queue.program k) alternate) call zero test history) result

def issueLaw (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3)
    (a i table log labels tape w shelf args vals certs f origin : Term n) :=
  let pol := policyAt k init (routeAt k other) rest (Queue.route k alternate) fallback
  Formula.imp (Call.activeCall k init (routeAt k other) rest (Queue.route k alternate) fallback scanner
      a i table log labels w shelf args vals certs f origin)
    (.imp (.eq (Annotation.left (note (selectedKey args certs f))) .zero)
      (.imp (.eq (Service.mode (note (selectedKey args certs f))) (.numeral 4))
        (.imp (Bind.before k pol a i table log labels tape args certs f)
          (.imp (protectedAt k pol a i tape w args vals certs)
            (issuedCall k init other rest alternate fallback scanner a i table log labels tape shelf args certs f origin)))))

def issueInPRA (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (issueLaw k init other rest alternate fallback scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  iterate 5 apply Proof.impIntro
  exact continueRight (n := 13) (k := k) (init := init) (other := other) (rest := rest) (alternate := alternate)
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
