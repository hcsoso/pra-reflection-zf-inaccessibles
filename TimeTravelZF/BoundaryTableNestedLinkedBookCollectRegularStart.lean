import TimeTravelZF.BoundaryTableNestedLinkedBookCollectRegularInitial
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
namespace Initial
variable {next : Term n}

def pairAt (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (a i table log labels w shelf ctx xs cs j l : Term n) :=
  let X := Facts.pt w l
  let y := Facts.pt w j
  let no := Exit.neg (Seal.Regular.target l)
  let d := Inputs.pick ctx xs no
  let c := Join.aligned w ctx xs cs no
  let m := Inputs.pick ctx xs (joinCode 1 j l)
  Offer.entry k init rest fallback scanner a (.unary .succ i) table log labels shelf X y d c m

def start (I : Nat)
    (old : Proof Δ (live k init (emitAt k rest) (update k fallback) scanner a i table pc x log labels w shelf ctx xs cs next))
    (deep : Proof Δ (ArithmeticReturn.checks log shelf ctx xs cs))
    (range : Proof Δ (Inputs.inRange (Env.obj w) (.numeral I)))
    (yes : Proof Δ (mem ctx (joinCode 1 j (.numeral I))))
    (no : Proof Δ (mem ctx (Exit.neg (Seal.Regular.target (.numeral I)))))
    (sent : Proof Δ (Batch.Mixed.Refill.sent k (Block.policyAt k init (emitAt k rest) (update k fallback))
      (SourceBudget.input k a) i (Facts.pt w j))) :
    Proof Δ (pairAt k init rest fallback scanner a i table log labels w shelf ctx xs cs j (.numeral I)) := by
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init (emitAt k rest) (update k fallback)
  let src := Batch.Mixed.now k pol g i
  let dst := Batch.Mixed.now k pol g (.unary .succ i)
  let y := Facts.pt w j
  let X := Facts.pt w (.numeral I)
  let den : Term n := Exit.neg (Seal.Regular.target (.numeral I))
  let d := Inputs.pick ctx xs den
  let c := Join.aligned w ctx xs cs den
  have state := Proof.conjLeft old
  have site := Proof.conjLeft (Proof.conjRight state)
  have rows := Proof.conjLeft (Proof.conjRight (Proof.conjRight state))
  have checks := Proof.conjLeft (Proof.conjRight (Proof.conjRight old))
  have ready : Proof Δ (Synthesis.ready k (header g).budget table src.log src.board log
      (size log) w ctx xs cs labels) :=
    .conjIntro rows (.conjIntro checks (.conjRight deep))
  have member := Regular.literal (Join.align rows yes) (.conjLeft (Synthesis.align ready yes)) (.refl _) (.refl _)
  have edge := Proof.conjLeft member
  have pin := Proof.conjLeft (Proof.conjLeft (Proof.conjRight site))
  have board := replaceBound (Prefix.Check.countEq (archive k src.log) k src.board) (.refl _) (.conjLeft edge)
  have allow : Proof Δ (Frame.mayPin k src.board y) :=
    .conjIntro board (.impIntro (.absurd (.impElim (.logical (.premise .zero)) (PRA.under _ pin))))
  have result := Regular.advance (Proof.conjLeft state) (.conjLeft (.conjRight old)) sent allow
  have reset := Proof.conjRight (Proof.conjRight (Proof.conjLeft result))
  have fields := Proof.conjRight (Proof.conjRight reset)
  have eq := Proof.conjLeft (Proof.conjRight fields)
  have pages := Proof.conjLeft fields
  have ctl := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight fields)))
  have more := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight ctl)))
  have gradeEq := Proof.conjLeft (Proof.conjRight more)
  have data := Proof.conjRight (Proof.conjRight (Proof.conjRight site))
  have grade := replaceBound gradeEq.symmEq (.refl _) (.conjLeft (.conjRight (.conjRight data)))
  have converted := convert I y range (Join.align rows no)
  have updated := Nested.change pages eq (Refill.archiveAt y converted)
  have mem := Refill.carry (src := src) (dst := dst) eq member
  have inputs := assemble (c := c) (d := d) (a := X) (y := y) updated mem
  exact .conjIntro (.conjLeft (.conjRight result)) (.conjIntro (.conjRight (.conjRight result))
    (.conjIntro (.conjLeft deep) (.conjIntro grade (.conjIntro (Regularity.resetCandidate eq board) inputs))))

end Initial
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
