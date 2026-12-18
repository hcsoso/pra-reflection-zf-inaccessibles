import TimeTravelZF.BoundaryTableNestedLinkedBookCollectLeastClash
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
namespace Least
namespace Drawing
open Initial.Journal (bookAt tokens proofsAt)
open Source.Quote (form)
variable {origin : Term n} {fallback : Program 3}

def targetFormula (A : Aux.F) (t : Aux.Num) : Term n := val (form (A.instN t))

def command (k : Nat) (A : Aux.F) (t : Aux.Num) (N p b log shelf w ctx xs cs origin : Term n) :=
  let j := Truth.value w t
  let v := dataAt k A N p b log shelf w ctx xs cs j
  let f : Term n := targetFormula A t
  let x := Inputs.pick ctx xs f
  let c := Join.aligned w ctx xs cs f
  Synthesis.request (formulas A) (Initial.treesAt A w j x c (tokens v) (proofsAt v))
    (Minimum.goal A) (bookAt v) (snd v) origin

def launched (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (A : Aux.F) (t : Aux.Num) (a i table labels log shelf w ctx xs cs origin : Term n) :=
  let g := SourceBudget.input k a
  let src := Batch.Mixed.now k (Block.policyAt k init (emitAt k rest) (update k fallback)) g i
  let j := Truth.value w t
  let v := dataAt k A (header g).budget src.log src.board log shelf w ctx xs cs j
  let f : Term n := targetFormula A t
  let x := Inputs.pick ctx xs f
  let c := Join.aligned w ctx xs cs f
  Synthesis.outcome k init rest fallback scanner a (.unary .succ i) table (bookAt v)
    (paddedAt labels j) w (snd v) (formulas A)
    (Initial.treesAt A w j x c (tokens v) (proofsAt v)) (Minimum.goal A) origin

def incoming (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (A : Aux.F) (t : Aux.Num) (a i table labels log shelf w ctx xs cs : Term n) :=
  let g := SourceBudget.input k a
  let E := emitAt k rest
  let D := update k fallback
  let src := Batch.Mixed.now k (Block.policyAt k init E D) g i
  let N := (header g).budget
  Formula.conj (prepared k init (Block.tickets k E) (Block.updatesAt D) scanner a i table labels log shelf)
    (.conj (Synthesis.ready k N table src.log src.board log (size log) w ctx xs cs labels)
      (.conj (Deep.Saved.valid log shelf)
        (.conj (mem ctx (targetFormula A t))
          (.conj (mem ctx (Exit.neg (Minimum.goal A)))
            (.conj (.eq (Command.pointer src.board) .zero)
              (.conj (Env.live (width k src.board) (Env.obj w))
                (.conj (Internal.lower N (required (Minimum.goal A)))
                  (.conj (nonzeroTerm (Frame.fuel src.board)) (Internal.lower src.grade .one)))))))))

def instructions (k : Nat) (init : Program 1) (rest fallback : Program 3)
    (A : Aux.F) (t : Aux.Num) (a i log shelf w ctx xs cs origin : Term n) :=
  let g := SourceBudget.input k a
  let E := emitAt k rest
  let D := update k fallback
  let pol := Block.policyAt k init E D
  let src := Batch.Mixed.now k pol g i
  Formula.conj (.eq (Batch.Mixed.action k pol g i) (Batch.Mixed.requestRoofs (Truth.value w t)))
    (.eq (Block.queued k init E D g (.unary .succ i))
      (command k A t (header g).budget src.log src.board log shelf w ctx xs cs origin))

def launch {A : Aux.F} (member : A ∈ Minimum.Gate.catalog) (t : Aux.Num)
    (old : Proof Δ (incoming k init rest fallback scanner A t a i table labels log shelf w ctx xs cs))
    (cmd : Proof Δ (instructions k init rest fallback A t a i log shelf w ctx xs cs origin)) :
    Proof Δ (launched k init rest fallback scanner A t a i table labels log shelf w ctx xs cs origin) := by
  let g := SourceBudget.input k a
  let E := emitAt k rest
  let D := update k fallback
  let src := Batch.Mixed.now k (Block.policyAt k init E D) g i
  let N := (header g).budget
  let f : Term n := targetFormula A t
  let j := Truth.value w t
  let x := Inputs.pick ctx xs f
  let c := Join.aligned w ctx xs cs f
  let v := dataAt k A N src.log src.board log shelf w ctx xs cs j
  have h := Proof.conjRight old
  have rows := Proof.conjLeft h
  have data := Proof.conjRight h
  have hits := Proof.conjRight data
  have neg := Proof.conjRight hits
  have ptr := Proof.conjRight neg
  have env := Proof.conjRight ptr
  have budget := Proof.conjRight env
  have fuel := Proof.conjRight budget
  have yes := Proof.conjLeft hits
  have req : Proof Δ (supplied k init (Block.tickets k E) (Block.updatesAt D) scanner A t
      a i table labels log shelf w ctx xs cs x c) :=
    .conjIntro (.conjIntro (.conjLeft old) (.conjIntro (.conjIntro (.conjLeft cmd) (.conjLeft fuel))
      (.conjIntro (.conjLeft data) (.conjIntro (.conjLeft rows)
        (.conjIntro (.conjLeft neg) (.conjIntro (.conjLeft ptr)
          (.conjIntro (.conjLeft env) (.conjLeft budget))))))))
      (.conjIntro (Join.align (.conjLeft rows) yes) (Synthesis.align rows yes))
  have done := confront member t req
  have out := Proof.conjLeft done
  have same := Opening.gradeAfter (Proof.conjLeft (Proof.conjLeft out))
  have post := Proof.conjRight out
  have ready := Proof.conjLeft post
  have armedNow : Proof Δ (Service.armed k init rest fallback scanner a (.unary .succ i) table
      (bookAt v) (paddedAt labels j) (snd v) (command k A t N src.log src.board log shelf w ctx xs cs origin)) :=
    .conjIntro (.conjLeft ready) (.conjIntro (.conjRight ready)
      (.conjIntro (replaceBound same.symmEq (.refl _) (.conjRight fuel)) (.conjRight cmd)))
  exact Synthesis.dispatchArmed armedNow
    (.conjIntro (.conjRight done) (.conjIntro (.conjLeft (.conjRight post))
      (.conjIntro (memTail _ (memHead _ _)) (memHead _ _)))) (.refl _)

def launchLaw (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (A : Aux.F) (t : Aux.Num) (a i table labels log shelf w ctx xs cs origin : Term n) :=
  Formula.imp (incoming k init rest fallback scanner A t a i table labels log shelf w ctx xs cs)
    (.imp (instructions k init rest fallback A t a i log shelf w ctx xs cs origin)
      (launched k init rest fallback scanner A t a i table labels log shelf w ctx xs cs origin))

def launchInPRA (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    {A : Aux.F} (member : A ∈ Minimum.Gate.catalog) (t : Aux.Num) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (launchLaw k init rest fallback scanner A t (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro (launch member t (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))

end Drawing
end Least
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
