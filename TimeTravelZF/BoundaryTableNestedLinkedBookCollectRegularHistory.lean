import TimeTravelZF.BoundaryTableNestedLinkedBookCollectRegularSafe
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
open Seal.Regular.Gate (firstRep)
open Seal.Regular (question depsCtx stash)

def historyAt (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3)
    (a i table log labels shelf args certs f : Term n) :=
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init (emitAt k (program k other (roof rest))) (update k (Regular.next alternate fallback))
  let j := Term.unary .succ (.unary .succ i)
  let src := Batch.Mixed.now k pol g j
  let z := selectedKey args certs f
  let X := firstRep (Annotation.frame (note z))
  let y := Regular.candidate k g args certs f
  let d := Env.get (savedXs z) .zero
  let m := payload k g args certs f
  let c := Env.get (savedTrees shelf z) .zero
  let nextLog := Cutting.extended k (header g).budget .zero question .zero log
    (Seal.Regular.frame X y) (stash d m) depsCtx src
  let stack := Travel.snoc shelf (pairTrees X y d c m)
  let emit := emitAt k (program k other (roof rest))
  let decide := update k (Regular.next alternate fallback)
  let J := Term.unary .succ j
  Formula.conj (Records.ready k init (Block.tickets k emit) (Block.updatesAt decide) scanner
    a J table nextLog stack (padLabels labels 2))
    (.conj (Book.current k init emit decide a J (padLabels labels 2) nextLog stack)
      (Deep.Saved.valid nextLog stack))

def history
    (ins : Proof Δ (Synthesis.inputs k init (program k other (roof rest)) (Regular.next alternate fallback)
      a i table log labels w shelf args vals certs f))
    (h : Proof Δ (pending k init (program k other (roof rest)) (Regular.next alternate fallback) scanner
      a i table log labels w shelf args certs f origin))
    (reg : Proof Δ (Transfer.Dest.regular (note (selectedKey args certs f))
      (refAt (fst (selectedKey args certs f))))) :
    Proof Δ (.conj (nextDraw k init other rest alternate fallback scanner a i table log labels shelf)
      (historyAt k init other rest alternate fallback scanner a i table log labels shelf args certs f)) := by
  have result := register ins h reg
  have move := Proof.conjLeft result
  have store := Proof.conjLeft (Proof.conjRight result)
  have gate := Proof.conjRight (Proof.conjRight result)
  have recs := Proof.conjLeft (Proof.conjRight move)
  have cur := Proof.conjLeft recs
  have clock := Proof.conjRight cur
  have sync := Proof.conjRight clock
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init (emitAt k (program k other (roof rest))) (update k (Regular.next alternate fallback))
  let src := Batch.Mixed.now k pol g (.unary .succ (.unary .succ i))
  let z := selectedKey args certs f
  let X := firstRep (Annotation.frame (note z))
  let y := Regular.candidate k g args certs f
  let d := Env.get (savedXs z) .zero
  let m := payload k g args certs f
  let t := Cutting.memo k (header g).budget .zero .zero (Seal.Regular.frame X y) (stash d m) src
  have safe := extendSafe (src := src) (a := X) (y := y) (d := d) (m := m) (Proof.conjRight sync) (cap k a) gate
  have source := extendSource (t := t) (reference log question depsCtx .zero .zero)
    (Proof.conjLeft (Proof.conjRight recs)) (Proof.conjLeft gate)
  exact .conjIntro move (.conjIntro (.conjIntro (.conjIntro (.conjLeft cur)
    (.conjIntro (.conjLeft clock) (.conjIntro (.conjLeft sync) safe)))
    (.conjIntro source (.conjLeft store))) (.conjRight store))

def historyLaw (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3)
    (a i table log labels w shelf args vals certs f origin : Term n) :=
  let z := selectedKey args certs f
  Formula.imp (Synthesis.inputs k init (program k other (roof rest)) (next alternate fallback) a i table log labels w shelf args vals certs f)
    (.imp (pending k init (program k other (roof rest)) (next alternate fallback) scanner a i table log labels w shelf args certs f origin)
      (.imp (Transfer.Dest.regular (note z) (refAt (fst z))) (.conj (nextDraw k init other rest alternate fallback scanner a i table log labels shelf)
        (historyAt k init other rest alternate fallback scanner a i table log labels shelf args certs f))))

def historyProof (a i table log labels w shelf args vals certs f origin : Term n) :
    Proof Δ (historyLaw k init other rest alternate fallback scanner a i table log labels w shelf args vals certs f origin) := by
  exact .impIntro (.impIntro (.impIntro (history (w := w) (vals := vals) (origin := origin)
    (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))

def historyInPRA (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (historyLaw k init other rest alternate fallback scanner (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))) := by
  repeat apply Proof.allIntro
  exact historyProof _ _ _ _ _ _ _ _ _ _ _ _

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
