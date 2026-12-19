import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyLeftTagReturn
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

namespace MobilePair
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

namespace Left
open Support.Check (rep)

namespace ReserveCheck
open Path.Retain

def packetGuard : TagReturn.Guard where
  op := test
  positive := fun ne => positive ne
  change := by
    intro n Γ d e g f x z eq old
    exact give _ _ (.impIntro (.impElim (PRA.under _ (take old)) ((PRA.under _ eq).eqTrans assumeEq)))

def moveBoard (e : Proof Δ (.eq t s)) (ok : Proof Δ (tree s y f x c)) :
    Proof Δ (tree t y f x c) := by
  have arg := mapTwo .pairCode (Proof.refl .zero) (mapTwo .pairCode (.refl .zero) (mapTwo .pairCode e (.refl .zero)))
  exact .conjIntro (.conjLeft ok)
    ((mapTwo (paramCourse (Parametric.step test)) (.refl c) arg).eqTrans (.conjRight ok))

def shifted (pages : Proof Δ (.eq P p))
    (out : Proof Δ (.eq B (Merge.output k v b (Travel.fields a d pivot h z))))
    (old : Proof Δ (tree (snapshot k p b) y f x c)) :
    let q := Travel.fields a d pivot h z
    let t := Nested.Right.run k v q c
    Proof Δ (tree (snapshot k P B) (Nested.Right.moved k v y) f (ProofTree.Move.proofAt t) t) :=
  moveBoard (Paste.viewEq k pages out) (Transport.copyTree v a d pivot h z old)

def delivered (k : Nat) (N ctx cs f : Term n) (dst : Row n) :=
  let t := liveTree k N ctx cs f
  tree (snapshot k dst.log dst.board) (Shelf.target ctx cs f)
    (source (selectedKey ctx cs f)) (ProofTree.Move.proofAt t) (returnedTree k N ctx cs f)

def deliver (ok : let src := Batch.Mixed.now k policy g i
                  Proof Δ (rows (snapshot k src.log src.board) w ctx xs cs))
    (hit : Proof Δ (mem ctx f))
    (done : Proof Δ (Selected.linked k policy g i (selectedKey ctx cs f)))
    (matched : Proof Δ (matchAt k w f (selectedKey ctx cs f) (Batch.Mixed.now k policy g (.unary .succ i)))) :
    Proof Δ (delivered k (header g).budget ctx cs f (Batch.Mixed.now k policy g (.unary .succ i))) := by
  have pos := Parametric.Checked.take (Proof.conjRight (Proof.conjRight (Inputs.select ok hit)))
  have fields := Proof.conjRight (Proof.conjRight done)
  have pages := Proof.conjLeft fields
  have out := Proof.conjLeft (Proof.conjRight fields)
  have old := shifted pages out (Proof.conjLeft pos)
  have rel := Returning.ownerMatch (Proof.conjRight pos) matched
  exact TagReturn.rebuildValid (k := packetGuard) rel old

def firstReturn
    (call : Proof Δ (Call.activeCall k init other rest alternate fallback scanner
      a i table log labels w shelf args vals certs f origin))
    (zero : Proof Δ (.eq (Annotation.left (note (selectedKey args certs f))) .zero))
    (checkedRows : Proof Δ (current k (policyAt k init other rest alternate fallback) a i w args vals certs)) :
    let g := SourceBudget.input k a
    let pol := policyAt k init other rest alternate fallback
    Proof Δ (delivered k (header g).budget args certs f (Batch.Mixed.now k pol g (.unary .succ i))) := by
  have data := Proof.conjRight (Proof.conjRight (Proof.conjRight call))
  have pending := Proof.conjLeft (Proof.impElim (Proof.conjLeft data) zero)
  have landed := Proof.conjLeft pending
  have matched := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight landed))))
  exact deliver checkedRows (.conjRight (.conjRight (.conjRight (.conjLeft call)))) (.conjLeft landed) matched

def firstLaw (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3)
    (a i table log labels w shelf args vals certs f origin : Term n) :=
  let pol := policyAt k init other rest alternate fallback
  let g := SourceBudget.input k a
  Formula.imp (Call.activeCall k init other rest alternate fallback scanner
      a i table log labels w shelf args vals certs f origin)
    (.imp (.eq (Annotation.left (note (selectedKey args certs f))) .zero)
      (.imp (current k pol a i w args vals certs)
        (delivered k (header g).budget args certs f (Batch.Mixed.now k pol g (.unary .succ i)))))

def firstInPRA (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (firstLaw k init other rest alternate fallback scanner (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))) := by
  repeat apply Proof.allIntro
  iterate 3 apply Proof.impIntro
  exact firstReturn (n := 12) (k := k) (init := init) (other := other) (rest := rest) (alternate := alternate)
    (fallback := fallback) (scanner := scanner) (a := .var 11) (i := .var 10) (table := .var 9)
    (log := .var 8) (labels := .var 7) (w := .var 6) (shelf := .var 5) (args := .var 4)
    (vals := .var 3) (certs := .var 2) (f := .var 1) (origin := .var 0)
    (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise (.succ .zero))) (.logical (.premise .zero))

end ReserveCheck
end Left
end MobilePair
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
