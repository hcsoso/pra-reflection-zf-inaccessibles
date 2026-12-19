import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyLeftPay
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

variable {bound : Term n}
open Seal.Match (markDot)

def earlier (k : Nat) (N p t j key : Term n) :=
  Formula.conj (Travel.slot p t (Env.get p t)) (paying k N (Env.get p t) j key)

def pivotRead (past : Proof Δ (Travel.slot (archive k p) t u))
    (target : Proof Δ (Seal.Match.target u j key N)) :
    Proof Δ (earlier k N p t j key) := by
  have len := replaceBound (View.mappedSize _ _ _) (.refl _) (Grid.inside past)
  have hit := Inputs.available (g := p) (i := t) len
  have page := (Inputs.value past).symmEq.eqTrans ((Inputs.value
    (mappedSlot (pageReader k) .zero hit)).eqTrans (pageEq k _))
  have eq := mapOne .leftCode ((pairFields.right (Term.zero (n := n)) _).eqTrans page.symmEq)
  exact .conjIntro hit (pay (ar := .zero)
    ((mapTwo Lists.lookup eq (.refl _)).eqTrans target))

def fromBank (h : Proof Δ (Bank.recovered k N p table log labels tape bound s key F xs e)) :
    Proof Δ (earlier k N p (Seal.Records.tick s e) (Seal.Match.pivot e) key) := by
  have info := Proof.conjRight h
  exact pivotRead (.conjLeft (.conjRight info)) (.conjLeft (.conjLeft info))

def markerData (k : Nat) (p b y e : Term n) :=
  let s := snapshot k p b
  let d := physical k b (fst (rhs e))
  let j := Seal.Match.pivot e
  let w := Travel.Agreement.image (markDot s e) j
  Formula.conj (Return.ordinary k b (fst (rhs e)) d)
    (.conj (.eq (.unary Machine.Trip.flag d) .one)
      (.conj (.eq (Return.tick d) (Seal.Records.tick s e))
        (.conj (Travel.slot (Return.history d) j w) (Return.same b w y))))

def markerRead (h : Proof Δ (strong k (snapshot k p b) tape bound i y e)) :
    Proof Δ (markerData k p b y e) := by
  have guard := Proof.conjLeft h
  have live := Seal.readLoc (Proof.conjLeft (Proof.conjRight guard))
  have loc := Proof.conjRight (Proof.conjLeft (Proof.conjRight (Proof.conjRight guard)))
  have raw := inspect live.mark (Proof.conjRight (Proof.conjRight h))
  have data := Proof.conjRight raw
  have info := Proof.conjRight data
  have hist := Proof.conjRight (Proof.conjRight info)
  have rel := Proof.conjRight loc
  have hit := changeMem (mapOne .leftCode (Prefix.Check.graphEq (archive k p) k b).symmEq)
    (Proof.conjRight (Proof.conjRight rel))
  exact .conjIntro (.conjLeft raw)
    (.conjIntro ((Proof.conjLeft data).eqTrans live.shape.markRoof)
      (.conjIntro (.conjLeft info)
        (.conjIntro ((mapTwo Lists.lookup hist (.refl _)).eqTrans (.conjLeft loc)) hit)))

def readLaw (k : Nat) (N p table log labels tape bound b key F xs i y e : Term n) :=
  let s := snapshot k p b
  Formula.imp (strong k s tape bound i y e)
    (.imp (Bank.recovered k N p table log labels tape bound s key F xs e)
      (.conj (markerData k p b y e) (earlier k N p (Seal.Records.tick s e) (Seal.Match.pivot e) key)))

def readInPRA (k : Nat) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (readLaw k (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro (.conjIntro (markerRead (.logical (.premise (.succ .zero)))) (fromBank (.logical (.premise .zero)))))


def guards (h : Proof Δ (Bank.result k N p table b log labels tape bound key F xs w x c))
    (payer : Proof Δ (Travel.slot (dots (snapshot k p b)) (Facts.pt w .zero)
      (Support.point N (Facts.pt w .zero) key .zero)))
    (mark : Proof Δ (mem (companions b) (pair (Facts.pt w .zero) (.unary .succ (Facts.pt w .zero)))))
    (paid : Proof Δ (Internal.lower N .one)) :
    let y := Facts.pt w .zero
    let e := lhs (rhs x)
    let s := snapshot k p b
    let j := Seal.Match.pivot e
    let r := fst (rhs e)
    let u := Env.get p (Seal.Records.tick s e)
    Return.Guards Δ k N p b y (.unary .succ y) r j (physical k b y) (physical k b r)
      u (physical k u j) (Travel.Agreement.image (markDot s e) j) := by
  have info := Proof.conjRight h
  have marker := markerRead (Proof.conjLeft (Proof.conjLeft info))
  have old := fromBank (Proof.conjRight info)
  have now := pay payer
  have data := Proof.conjRight marker
  have rest := Proof.conjRight data
  have hist := Proof.conjRight rest
  have prev := Proof.conjRight old
  have curr := Proof.conjRight now
  exact ⟨mark, .conjLeft now, .conjLeft marker, .conjLeft data,
    (mapTwo Lists.lookup (.refl _) (.conjLeft rest)).eqTrans (.conjLeft old),
    .conjLeft prev, .conjLeft hist,
    positiveOf (replaceBound (Proof.conjRight curr).symmEq (.refl _) paid),
    .conjRight (.conjRight prev), .conjRight hist,
    (Proof.conjLeft (Proof.conjRight prev)).eqTrans (Proof.conjLeft curr).symmEq⟩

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
