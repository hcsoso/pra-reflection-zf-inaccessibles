import TimeTravelZF.BoundaryTableNestedLinkedBookCollectRegularDependencies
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
namespace Regular
namespace Refill
variable {other alternate : Program 3} {args vals certs origin : Term n}

def roof (rest : Program 3) := switchAt 16 Block.roofTicket rest

def drawCommand (k : Nat) (other rest : Program 3) (i v g x : Term n) :
    Proof Δ (.eq (.ternary (Block.tickets k (emitAt k (program k other (roof rest)))) i (pair v (tagged 15 x)) g)
      (Batch.Mixed.original (Command.issuePair (Generate.decode v).board .zero))) :=
  (Dispatch.skip (j := 15) (a := 11) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 15) (a := 12) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 15) (a := 13) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 15) (a := 14) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 15) (a := 8) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 15) (a := 5) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 15) (a := 6) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 15) (a := 3) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 15) (a := 9) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 15) (a := 10) (by decide) _ _ _ _ _ _).eqTrans
    ((hit 15 _ _ _ _ _ _).eqTrans (Block.roofEq _ _ _ _)))))))))))

def available (eq : Proof Δ (.eq (Frame.fuel b) (header (SourceBudget.input k a)).budget)) :
    Proof Δ (nonzeroTerm (Frame.fuel b)) := by
  have h := eq.eqTrans (readRoot k (.unary (SourceBudget.fuel k) a) a).budget
  exact positiveOf (replaceBound h.symmEq (.refl _) (Ordinary.liftBy 1 (fitOfGap (zeroAdd _))))

def drawn (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i table log labels shelf : Term n) :=
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  let j := Term.unary .succ i
  Formula.conj (Batch.Mixed.pairResult k pol g i)
    (.conj (Records.ready k init (Block.tickets k rest) (Block.updatesAt decide) scanner
      a j table log shelf (padLabels labels 2))
      (Book.current k init rest decide a j (padLabels labels 2) log shelf))

def draw
    (old : Proof Δ (Records.ready k init (Block.tickets k rest) (Block.updatesAt decide) scanner
      a i table log shelf labels))
    (prior : Proof Δ (Book.current k init rest decide a i labels log shelf))
    (cmd : Proof Δ (Batch.Mixed.atPair k (Block.policyAt k init rest decide) (SourceBudget.input k a) i))
    (fuel : Proof Δ (nonzeroTerm (Frame.fuel (Batch.Mixed.now k (Block.policyAt k init rest decide)
      (SourceBudget.input k a) i).board))) :
    Proof Δ (drawn k init rest decide scanner a i table log labels shelf) := by
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  let src := Batch.Mixed.now k pol g i
  let dst := Batch.Mixed.now k pol g (.unary .succ i)
  have cur := Proof.conjLeft old
  have passed := Proof.conjLeft cur
  have clock := Proof.conjRight cur
  have sync := Proof.conjRight clock
  have state := Batch.Mixed.reached passed
  have step := Batch.Mixed.pairRun passed (Proof.conjLeft state) cmd fuel
  have records := skipPair step (Proof.conjRight old)
  have len := Proof.conjLeft sync
  have safe := Proof.conjRight sync
  have extended : Proof Δ (Safe.valid k (header g).budget src.log src.board (padLabels labels 2) log) :=
    .conjIntro (.conjLeft safe) (SetLog.advance (fun h => h) (fun hit => padKeep 2 hit) (.conjRight safe))
  have growLabels : Ledger.Extends (rise labels) (rise (padLabels labels 2)) := by
    simp only [padLabels,Travel.snoc,TreeScan.push,rise,Term.rename_binary,Term.rename_zero]
    intro Γ j u h
    exact padKeep 2 h
  have book : Proof Δ (holds k (padLabels labels 2) dst.log log shelf) := by
    refine Book.grow ?_ growLabels len (.conjRight (.conjRight (.conjLeft state))) (.conjRight (.conjRight old))
      prior
    intro A j u slot
    exact pairSlot (PRA.under A step) slot
  have eq := (Labels.padded 2 len).eqTrans (doubleClock step).symmEq
  exact .conjIntro step (.conjIntro (.conjIntro (.conjIntro (.conjLeft step)
    (.conjIntro (Labels.pairTape (.conjLeft clock) cmd step) (.conjIntro eq (Safe.pairStep step extended)))) records)
    book)

def nextDraw (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3)
    (a i table log labels shelf : Term n) :=
  drawn k init (emitAt k (program k other (roof rest))) (update k (Regular.next alternate fallback))
    scanner a (.unary .succ (.unary .succ i)) table log labels shelf

def play
    (st : Proof Δ (staged k init other (roof rest) alternate fallback scanner a i table log labels shelf args certs f origin)) :
    Proof Δ (nextDraw k init other rest alternate fallback scanner a i table log labels shelf) := by
  have info := Proof.conjRight (Proof.conjRight (Proof.conjLeft st))
  have cmd := (Proof.conjLeft (Controller.output (Proof.conjRight st))).eqTrans (drawCommand _ _ _ _ _ _ _)
  have ready := Proof.conjLeft (renewed st)
  exact draw (.conjLeft info) (.conjRight info) cmd (available (.conjRight (.conjRight ready)))

def drawLaw (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3)
    (a i table log labels w shelf args vals certs f origin : Term n) :=
  let z := selectedKey args certs f
  Formula.imp (Synthesis.inputs k init (program k other (roof rest)) (next alternate fallback) a i table log labels w shelf args vals certs f)
    (.imp (pending k init (program k other (roof rest)) (next alternate fallback) scanner a i table log labels w shelf args certs f origin)
      (.imp (Transfer.Dest.regular (note z) (refAt (fst z))) (nextDraw k init other rest alternate fallback scanner a i table log labels shelf)))

def drawProof (a i table log labels w shelf args vals certs f origin : Term n) :
    Proof Δ (drawLaw k init other rest alternate fallback scanner a i table log labels w shelf args vals certs f origin) := by
  unfold drawLaw
  repeat apply Proof.impIntro
  have h := stage (alternate := alternate) (other := other) (init := init) (rest := roof rest) (fallback := fallback)
    (scanner := scanner) (a := a) (i := i) (table := table) (log := log) (w := w) (shelf := shelf)
    (vals := vals) (origin := origin) (args := args) (certs := certs) (labels := labels) (f := f) (k := k)
    (Δ := Transfer.Dest.regular (note (selectedKey args certs f)) (refAt (fst (selectedKey args certs f))) ::
      pending k init (program k other (roof rest)) (Regular.next alternate fallback) scanner a i table log labels w shelf args certs f origin ::
      Synthesis.inputs k init (program k other (roof rest)) (Regular.next alternate fallback) a i table log labels w shelf args vals certs f :: Δ)
    (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise (.succ .zero))) (.logical (.premise .zero))
  exact play h

def drawInPRA (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (drawLaw k init other rest alternate fallback scanner (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))) := by
  repeat apply Proof.allIntro
  exact drawProof _ _ _ _ _ _ _ _ _ _ _ _

end Refill
end Regular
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
