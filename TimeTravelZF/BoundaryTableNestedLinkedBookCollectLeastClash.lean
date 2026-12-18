import TimeTravelZF.BoundaryTableNestedLinkedBookCollectLeastPositive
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

def supplied (k : Nat) (init : Program 1) (emit decide scanner : Program 3)
    (A : Aux.F) (t : Aux.Num) (a i table labels log shelf w ctx xs cs x c : Term n) :=
  let g := SourceBudget.input k a
  let src := Batch.Mixed.now k (strategy k init emit decide) g i
  Formula.conj (request k init emit decide scanner A a i (Truth.value w t) table labels log shelf w ctx xs cs)
    (verified k labels (header g).budget table src.log src.board (snapshot k src.log src.board)
      log (size log) w (val (form (A.instN t))) x c)

def clash (k : Nat) (init : Program 1) (emit decide scanner : Program 3)
    (A : Aux.F) (t : Aux.Num) (a i table labels log shelf w ctx xs cs x c : Term n) :=
  let g := SourceBudget.input k a
  let pol := strategy k init emit decide
  let src := Batch.Mixed.now k pol g i
  let dst := Batch.Mixed.now k pol g (.unary .succ i)
  let N := (header g).budget
  let j := Truth.value w t
  let v := dataAt k A N src.log src.board log shelf w ctx xs cs j
  Formula.conj (outputAt k init emit decide scanner A a i j table labels log shelf w ctx xs cs)
    (Synthesis.ready k N table dst.log dst.board (bookAt v) (size (bookAt v)) w (formulas A)
      (Initial.arguments j x (tokens v)) (Initial.treesAt A w j x c (tokens v) (proofsAt v))
      (paddedAt labels j))

def confront {A : Aux.F} (member : A ∈ Minimum.Gate.catalog) (t : Aux.Num)
    (h : Proof Δ (supplied k init emit decide scanner A t a i table labels log shelf w ctx xs cs x c)) :
    Proof Δ (clash k init emit decide scanner A t a i table labels log shelf w ctx xs cs x c) := by
  have req := Proof.conjLeft h
  have done := draw member req
  have pos := preserveOne A (Proof.conjLeft req) (Proof.conjLeft done) (Proof.conjRight h) ctx xs cs
  have stack := Proof.conjRight (Proof.conjRight (Proof.conjRight done))
  exact .conjIntro done (Initial.prepare A t pos (.conjLeft stack))

def clashLaw (k : Nat) (init : Program 1) (emit decide scanner : Program 3)
    (A : Aux.F) (t : Aux.Num) (a i table labels log shelf w ctx xs cs x c : Term n) :=
  Formula.imp (supplied k init emit decide scanner A t a i table labels log shelf w ctx xs cs x c)
    (clash k init emit decide scanner A t a i table labels log shelf w ctx xs cs x c)

def clashInPRA (k : Nat) (init : Program 1) (emit decide scanner : Program 3)
    {A : Aux.F} (member : A ∈ Minimum.Gate.catalog) (t : Aux.Num) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (clashLaw k init emit decide scanner A t (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (confront member t (.logical (.premise .zero)))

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
