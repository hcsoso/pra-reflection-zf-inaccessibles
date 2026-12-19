import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyRegister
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

namespace Replay
namespace SetReply
open Reindex
open Shelf (liveTree returnedTree)
open Support.Check.Origin (insMatrix colMatrix colHole)
open Support.Check.Scope (bodyOf argsOf)
variable {args vals certs origin : Term n} {fallback other alternate : Program 3}

namespace Ticket
variable {tape : Term n} {ρ : Program 2}
open Support.Check.Origin (label)

open Collection.Service (modeCode modeEq)
open Collection.Service.Regular (bypass)


def sendAt (k : Nat) (other rest : Program 3) := Service.emitAt k (Call.requestAt k (route other) rest)
def replyAt (k : Nat) (alternate fallback : Program 3) := Service.update k (Call.responseAt k alternate fallback)

def dispatchPolicy (k : Nat) (init : Program 1) (other rest alternate fallback : Program 3) :=
  Block.policyAt k init (sendAt k other rest) (replyAt k alternate fallback)

def backed (k : Nat) (policy : Program 3) (a i table log labels tape args certs f : Term n) :=
  let g := SourceBudget.input k a
  let N := (header g).budget
  let dst := Batch.Mixed.now k policy g (.unary .succ i)
  Formula.conj (Credit.funded log)
    (.conj (.eq (size tape) (size dst.log))
      (.conj (valid k labels tape N dst.log table log)
        (.conj (Seal.Match.valid labels tape N)
          (Seal.Tree.ok labels tape (size tape) (snapshot k dst.log dst.board)
            (returnedTree k N args certs f)))))

def advanced (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3)
    (a i table log labels tape shelf args certs f : Term n) :=
  let pol := dispatchPolicy k init other rest alternate fallback
  Formula.conj (Service.Regular.Refill.drawn k init (sendAt k other rest) (replyAt k alternate fallback)
    scanner a (.unary .succ i) table log labels shelf)
    (completed k pol a i table log labels tape args certs f)

set_option maxHeartbeats 1800000 in
def send
    (call : Proof Δ (Call.activeCall k init (route other) rest alternate fallback scanner
      a i table log labels w shelf args vals certs f origin))
    (zero : Proof Δ (.eq (Annotation.left (note (selectedKey args certs f))) .zero))
    (test : Proof Δ (.eq (Service.mode (note (selectedKey args certs f))) (.numeral 4)))
    (book : Proof Δ (backed k (dispatchPolicy k init other rest alternate fallback) a i table log labels tape args certs f)) :
    Proof Δ (advanced k init other rest alternate fallback scanner a i table log labels tape shelf args certs f) := by
  let g := SourceBudget.input k a
  let pol := dispatchPolicy k init other rest alternate fallback
  have ins := Proof.conjLeft call
  have out := Proof.conjRight call
  have data := Proof.conjRight (Proof.conjRight out)
  have pending := Proof.conjLeft (Proof.impElim (Proof.conjLeft data) zero)
  have landed := Proof.conjLeft pending
  have link := Proof.conjLeft landed
  have state := Proof.conjRight landed
  have records := Proof.conjLeft state
  have len := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjLeft records)))
  have routes := Proof.conjRight (Proof.conjRight pending)
  have safe := modeFour (Proof.conjLeft routes) test
  have q := Proof.conjRight (Proof.conjRight routes)
  have tag := (modeEq (Batch.Mixed.reg k pol g (.unary .succ i)) args certs f log shelf origin).eqTrans test
  have forward := bypass (d := 2) (other := Call.minEmit k (route other)) (alternate := Call.minReply k alternate)
    (rest := Service.Regular.Refill.roof (Call.Layout.ticket rest))
    (fallback := Service.Regular.Refill.decider k (Call.Layout.continuation k fallback))
    ins pending ((mapOne modeCode q).eqTrans tag)
  have action := Proof.conjLeft (Proof.conjRight (Proof.conjRight forward))
  have cmd : Proof Δ (Batch.Mixed.atPair k pol g (.unary .succ i)) :=
    action.eqTrans (command k other _ _ _ tag)
  have fuel := Credit.fuelAtReturn (g := g) (policy := pol) (i := i) (Proof.conjLeft (Proof.conjLeft ins))
    (Proof.conjLeft (Proof.conjRight (Proof.conjRight ins))) link (Proof.conjLeft book) zero (Proof.conjLeft safe)
  refine .conjIntro (Service.Regular.Refill.draw records (.conjLeft (.conjRight state)) cmd fuel) ?_
  exact continueRight ins out (.conjIntro zero (.conjIntro safe
    (.conjIntro cmd (.conjIntro fuel (.conjIntro len (.conjRight book))))))

def sendLaw (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3)
    (a i table log labels tape w shelf args vals certs f origin : Term n) :=
  let pol := dispatchPolicy k init other rest alternate fallback
  Formula.imp (Call.activeCall k init (route other) rest alternate fallback scanner
      a i table log labels w shelf args vals certs f origin)
    (.imp (.eq (Annotation.left (note (selectedKey args certs f))) .zero)
      (.imp (.eq (Service.mode (note (selectedKey args certs f))) (.numeral 4))
        (.imp (backed k pol a i table log labels tape args certs f)
          (advanced k init other rest alternate fallback scanner a i table log labels tape shelf args certs f))))

def sendInPRA (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (sendLaw k init other rest alternate fallback scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro (.impIntro (.impIntro (send (w := .var 6) (vals := .var 3) (origin := .var 0)
    (.logical (.premise (.succ (.succ (.succ .zero))))) (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))))

end Ticket
end SetReply
end Replay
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
