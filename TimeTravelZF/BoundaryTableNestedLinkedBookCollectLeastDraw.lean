import TimeTravelZF.BoundaryTableNestedLinkedBookCollectLeastHistory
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
open Reindex

def receiverInput (k : Nat) (A : Aux.F) (N table p b log w ctx xs cs : Term n) :=
  Formula.conj (Shelf.valid k N table p b log (size log) w ctx xs cs)
    (.conj (mem ctx (Exit.neg (Minimum.goal A)))
      (.conj (.eq (Command.pointer b) .zero)
        (.conj (Env.live (width k b) (Env.obj w)) (Internal.lower N (required (Minimum.goal A))))))

def pick (A : Aux.F) (ctx xs : Term n) := Inputs.pick ctx xs (Exit.neg (Minimum.goal A))

def loadSeed (A : Aux.F) (h : Proof Δ (receiverInput k A N table p b log w ctx xs cs)) :
    Proof Δ (Initial.seedInput k A N table p (debit b) log w (pick A ctx xs) (pick A ctx cs)) := by
  have rows := Proof.conjLeft h
  have data := Proof.conjRight h
  have entry := Shelf.select rows (Proof.conjLeft data)
  have vars := Proof.conjRight data
  have free := (pairFields.right (charge b) (Command.pointer b)).eqTrans (Proof.conjLeft vars)
  have ptr := (mapOne .rightCode (controlEq (Proof.refl (Δ := Δ) (debit b)))).eqTrans free
  have env := replaceBound (Frame.debitWidth k b).symmEq (.refl _) (Proof.conjLeft (Proof.conjRight vars))
  exact .conjIntro ptr (.conjIntro env (.conjIntro (Initial.fits A .zero rows (.conjLeft data))
    (.conjIntro (.conjRight (.conjRight vars)) (.conjIntro (Nested.pay (.conjLeft entry)) (.conjRight entry)))))

def dataAt (k : Nat) (A : Aux.F) (N p b log shelf w ctx xs cs j : Term n) :=
  let start := seed A log shelf w (pick A ctx xs) (pick A ctx cs)
  Initial.Journal.run k A (.unary .succ j) start N p (debit b) w

def request (k : Nat) (init : Program 1) (emit decide scanner : Program 3) (A : Aux.F)
    (a i j table labels log shelf w ctx xs cs : Term n) :=
  let g := SourceBudget.input k a
  let src := Batch.Mixed.now k (strategy k init emit decide) g i
  Formula.conj (prepared k init emit decide scanner a i table labels log shelf)
    (.conj (commandAt k init emit decide a i j)
      (.conj (Deep.Saved.valid log shelf)
        (receiverInput k A (header g).budget table src.log src.board log w ctx xs cs)))

def outputAt (k : Nat) (init : Program 1) (emit decide scanner : Program 3) (A : Aux.F)
    (a i j table labels log shelf w ctx xs cs : Term n) :=
  let g := SourceBudget.input k a
  let pol := strategy k init emit decide
  let src := Batch.Mixed.now k pol g i
  let dst := Batch.Mixed.now k pol g (.unary .succ i)
  let N := (header g).budget
  let t := dataAt k A N src.log src.board log shelf w ctx xs cs j
  let L := paddedAt labels j
  let next := bookAt t
  let r := Term.unary .succ j
  Formula.conj (effect k pol g i j)
    (.conj (prepared k init emit decide scanner a (.unary .succ i) table L next (snd t))
      (.conj (Deep.Saved.valid next (snd t))
        (Synthesis.ready k N table dst.log dst.board next (size next) (Minimum.frame w r)
          (Minimum.contextAt A r) (tokens t) (proofsAt t) L)))

def draw {A : Aux.F} (member : A ∈ Minimum.Gate.catalog)
    (req : Proof Δ (request k init emit decide scanner A a i j table labels log shelf w ctx xs cs)) :
    Proof Δ (outputAt k init emit decide scanner A a i j table labels log shelf w ctx xs cs) := by
  let g := SourceBudget.input k a
  let pol := strategy k init emit decide
  let src := Batch.Mixed.now k pol g i
  let dst := Batch.Mixed.now k pol g (.unary .succ i)
  let N := (header g).budget
  have pre := Proof.conjLeft req
  have rest := Proof.conjRight req
  have step := execute pre (Proof.conjLeft rest)
  have h := Proof.conjRight rest
  have ready := Proof.conjLeft pre
  have clock := Proof.conjLeft ready
  have id := Proof.conjRight (Proof.conjLeft (Batch.Mixed.reached (Proof.conjLeft clock)))
  have flags := Proof.conjRight (Proof.conjRight clock)
  have old := Proof.conjRight ready
  have start : Proof Δ (archiveState k scanner N table src.log (debit src.board) labels a log shelf) :=
    .conjIntro (.conjIntro (.conjLeft flags) (.conjIntro (Safe.relocate _ (.refl _) (.conjRight flags))
      (.conjIntro (.conjRight old) (.conjRight pre)))) (.conjIntro (.conjLeft old) (.conjLeft h))
  have journal := build member (.unary .succ j) (Prefix.Check.debitState id) start
    (loadSeed A (Proof.conjRight h))
  have eq := Proof.conjLeft (Proof.conjLeft step)
  have pages := Proof.conjLeft eq
  have board := Proof.conjLeft (Proof.conjRight eq)
  have data := Proof.conjLeft journal
  have kept := move pages (.refl _) dst.board (Proof.conjLeft data)
  have safe := Proof.conjRight kept
  have books := Proof.conjRight safe
  have active := Proof.conjLeft (Proof.conjLeft (Proof.conjRight step))
  have rows := Fresh.moveRows pages board (Proof.conjRight (Proof.conjRight journal))
  exact .conjIntro (.conjLeft step) (.conjIntro
    (.conjIntro (.conjIntro (.conjIntro (.conjLeft active)
      (.conjIntro (.conjLeft (.conjRight active)) (.conjIntro (.conjLeft kept) (.conjLeft safe))))
      (.conjIntro (.conjLeft (.conjRight data)) (.conjLeft books))) (.conjRight books))
    (.conjIntro (.conjRight (.conjRight data)) (Initial.ready A _ rows)))

def drawLaw (k : Nat) (init : Program 1) (emit decide scanner : Program 3) (A : Aux.F)
    (a i j table labels log shelf w ctx xs cs : Term n) :=
  Formula.imp (request k init emit decide scanner A a i j table labels log shelf w ctx xs cs)
    (outputAt k init emit decide scanner A a i j table labels log shelf w ctx xs cs)

def drawInPRA (k : Nat) (init : Program 1) (emit decide scanner : Program 3)
    {A : Aux.F} (member : A ∈ Minimum.Gate.catalog) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (drawLaw k init emit decide scanner A (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (draw member (.logical (.premise .zero)))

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
