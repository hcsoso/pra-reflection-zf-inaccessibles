import TimeTravelZF.BoundaryTableNestedLinkedBookCollectRegularEmit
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
variable {other : Program 3} {args vals certs origin : Term n}

def program (k : Nat) (other rest : Program 3) :=
  switchAt 10 (chooseReset k other) rest

def trigger (k : Nat) (other rest : Program 3) (i v g x : Term n) :
    Proof Δ (.eq (.ternary (Block.tickets k (emitAt k (program k other rest))) i (pair v (tagged 9 x)) g)
      (.ternary (chooseReset k other) i (pair v (tagged 9 x)) g)) :=
  (Dispatch.skip (j := 9) (a := 11) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 9) (a := 12) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 9) (a := 13) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 9) (a := 14) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 9) (a := 8) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 9) (a := 5) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 9) (a := 6) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 9) (a := 3) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 9) (a := 9) (by decide) _ _ _ _ _ _).eqTrans
    (hit 9 _ _ _ _ _ _)))))))))

def send
    (q : Proof Δ (.eq (Block.queued k init (emitAt k (program k other rest)) decide g i)
      (request u args certs f log shelf origin)))
    (reg : Proof Δ (Transfer.Dest.regular (note (selectedKey args certs f))
      (refAt (fst (selectedKey args certs f))))) :
    Proof Δ (Batch.Mixed.Refill.sent k (Block.policyAt k init (emitAt k (program k other rest)) decide)
      g i (candidate k g args certs f)) :=
  (Proof.conjLeft (Controller.output q)).eqTrans ((trigger _ _ _ _ _ _ _).eqTrans
    (selectReset _ _ _ _ _ _ _ _ _ reg))

def advanced (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i table log labels shelf x : Term n) :=
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  let j := Term.unary .succ i
  Formula.conj (Batch.Mixed.Refill.result k pol g i x)
    (.conj (Records.ready k init (Block.tickets k rest) (Block.updatesAt decide) scanner
        a j table log shelf labels)
      (Book.current k init rest decide a j labels log shelf))

def advance
    (old : Proof Δ (Records.ready k init (Block.tickets k rest) (Block.updatesAt decide) scanner
      a i table log shelf labels))
    (prior : Proof Δ (Book.current k init rest decide a i labels log shelf))
    (sent : Proof Δ (Batch.Mixed.Refill.sent k (Block.policyAt k init rest decide)
      (SourceBudget.input k a) i x))
    (allow : Proof Δ (Frame.mayPin k (Batch.Mixed.now k (Block.policyAt k init rest decide)
      (SourceBudget.input k a) i).board x)) :
    Proof Δ (advanced k init rest decide scanner a i table log labels shelf x) := by
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  let dst := Batch.Mixed.now k pol g (.unary .succ i)
  have cur := Proof.conjLeft old
  have passed := Proof.conjLeft cur
  have active := Proof.conjLeft (Batch.Mixed.reached passed)
  have done := Batch.Mixed.Refill.fire passed active sent allow
  have reset := Proof.conjRight (Proof.conjRight done)
  have pages := Proof.conjLeft (Proof.conjRight (Proof.conjRight reset))
  have clk := Proof.conjRight cur
  have sync := Proof.conjRight clk
  have len := (Proof.conjLeft sync).eqTrans (mapOne Lists.size pages).symmEq
  have tape := (Labels.advancePlain (Proof.conjLeft clk) sent).eqTrans
    (Labels.fixed _ (mapOne Lists.size pages))
  have safe := Safe.reset (Proof.conjRight sync) reset
  have store := Proof.conjRight old
  have book : Proof Δ (Book.holds k labels dst.log log shelf) := by
    refine Book.grow ?_ (fun h => h) (.conjLeft sync) (.conjRight (.conjRight active))
      (.conjRight store) prior
    intro A j u slot
    exact (mapTwo Lists.lookup (PRA.under A pages) (.refl j)).eqTrans slot
  exact .conjIntro done (.conjIntro (.conjIntro
    (.conjIntro (.conjLeft done) (.conjIntro tape (.conjIntro len safe))) (Records.reset store reset)) book)

def result (k : Nat) (init : Program 1) (other rest fallback scanner : Program 3)
    (a i table log labels shelf args certs f : Term n) :=
  let g := SourceBudget.input k a
  let emit := emitAt k (program k other rest)
  let decide := update k fallback
  let pol := Block.policyAt k init emit decide
  let j := Term.unary .succ i
  let dst := Batch.Mixed.now k pol g j
  Formula.conj (descent k (header g).budget labels args certs f dst)
    (advanced k init emit decide scanner a j table log labels shelf (candidate k g args certs f))

def run
    (ins : Proof Δ (Synthesis.inputs k init (program k other rest) fallback a i table log labels w shelf args vals certs f))
    (h : Proof Δ (pending k init (program k other rest) fallback scanner a i table log labels w shelf args certs f origin))
    (reg : Proof Δ (Transfer.Dest.regular (note (selectedKey args certs f))
      (refAt (fst (selectedKey args certs f))))) :
    Proof Δ (result k init other rest fallback scanner a i table log labels shelf args certs f) := by
  have ok := descend ins h reg
  have q := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight h)))
  have cmd := send q reg
  have state := Proof.conjRight (Proof.conjLeft h)
  exact .conjIntro ok (advance (.conjLeft state) (.conjLeft (.conjRight state)) cmd
    (.conjLeft (.conjRight (.conjRight ok))))

def runLaw (k : Nat) (init : Program 1) (other rest fallback scanner : Program 3)
    (a i table log labels w shelf args vals certs f origin : Term n) :=
  let z := selectedKey args certs f
  Formula.imp (Synthesis.inputs k init (program k other rest) fallback a i table log labels w shelf args vals certs f)
    (.imp (pending k init (program k other rest) fallback scanner a i table log labels w shelf args certs f origin)
      (.imp (Transfer.Dest.regular (note z) (refAt (fst z))) (result k init other rest fallback scanner a i table log labels shelf args certs f)))

def runProof (a i table log labels w shelf args vals certs f origin : Term n) :
    Proof Δ (runLaw k init other rest fallback scanner a i table log labels w shelf args vals certs f origin) :=
  .impIntro (.impIntro (.impIntro (run (other := other) (init := init) (rest := rest) (fallback := fallback)
    (scanner := scanner) (a := a) (i := i) (table := table) (log := log) (w := w) (shelf := shelf)
    (vals := vals) (origin := origin) (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))

def runInPRA (k : Nat) (init : Program 1) (other rest fallback scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (runLaw k init other rest fallback scanner (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))) := by
  repeat apply Proof.allIntro
  exact runProof _ _ _ _ _ _ _ _ _ _ _ _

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
