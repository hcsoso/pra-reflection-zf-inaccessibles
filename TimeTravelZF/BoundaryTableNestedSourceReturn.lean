import TimeTravelZF.BoundaryTableNestedSourceWrite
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
variable {dst : Term n}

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

def envAfter (old : Proof Δ (active k driver g i table log bound y ctx xs cs))
    (deny : Proof Δ (mem ctx (Exit.neg f)))
    (nz : Proof Δ (nonzeroTerm (Annotation.left (note (selectedKey ctx cs f)))))
    (done : Proof Δ (Carrier.payment k driver g i table F (selectedKey ctx cs f)))
    (env : Proof Δ (Env.live (Annotation.origin (note (selectedKey ctx cs f)))
      (Env.obj (Annotation.frame (note (selectedKey ctx cs f)))))) :
    Proof Δ (Env.live (width k (here k driver g (.unary .succ i)).board)
      (Env.obj (target ctx cs f))) := by
  let z := selectedKey ctx cs f
  have setup := book old deny nz
  have link := ChoiceBatch.unpack (Proof.conjLeft (Proof.conjRight (Proof.conjLeft setup)))
  have receipt := Proof.conjLeft (Proof.conjRight (Proof.conjLeft done))
  have data := Proof.conjRight (Proof.conjRight (Proof.conjLeft receipt))
  have board := Proof.conjRight (Proof.conjRight (Proof.conjRight data))
  have bound := Paste.boundOf (Merge.leftOrdinary (here k driver g i).board
    (trip (header g).budget z) link.pivot)
  have obj := Proof.conjLeft (ProofTree.Context.branchEnv (Δ := Δ) (counter (note z)) (Annotation.frame (note z)))
  exact replaceBound (mapOne (Machine.width k) board).symmEq
    (mapOne .succ (mapTwo (paramCourse Env.peakStep) obj.symmEq (.refl _)))
    (extendBound (withinPrev bound) env)

def returned (k : Nat) (driver scanner : Program 3) (p i table log ctx cs f shelf : Term n) :=
  let z := selectedKey ctx cs f
  let N := (header (SourceBudget.input k p)).budget
  running k driver scanner p (.unary .succ i) table (.unary .succ (counter (note z)))
    (Annotation.left (note z)) log (target ctx cs f)
    (TreeScan.push (ProofTree.Move.proofAt (liveTree k N ctx cs f)) (savedXs z))
    (TreeScan.push (source z) (savedCtx z))
    (TreeScan.push (returnedTree k N ctx cs f) (savedTrees shelf z)) shelf

def restore (old : Proof Δ (active k driver (SourceBudget.input k p) i table log (size log) y ctx xs cs))
    (savedProofs : Proof Δ (holds k scanner p log))
    (deny : Proof Δ (mem ctx (Exit.neg f)))
    (nz : Proof Δ (nonzeroTerm (Annotation.left (note (selectedKey ctx cs f)))))
    (done : Proof Δ (Carrier.next k driver (SourceBudget.input k p) i table log (size log) ctx cs f shelf F)) :
    Proof Δ (returned k driver scanner p i table log ctx cs f shelf) := by
  let z := selectedKey ctx cs f
  have data := selected savedProofs old deny nz
  have payment := Proof.conjLeft done
  have arrival := Proof.conjLeft payment
  have site := Proof.conjRight (Proof.conjRight arrival)
  have row := Proof.conjRight data
  have cost := Proof.conjRight row
  have obj := Proof.conjLeft (ProofTree.Context.branchEnv (Δ := Δ) (counter (note z)) (Annotation.frame (note z)))
  have fit := WidthScan.change (.refl _) (mapOne Lists.size obj.symmEq) (Proof.conjLeft row)
  exact .conjIntro (.conjLeft arrival) (.conjIntro (.conjLeft site)
    (.conjIntro (.conjLeft (.conjRight site)) (.conjIntro (.conjLeft cost)
    (.conjIntro (envAfter old deny nz payment (.conjRight cost))
    (.conjIntro fit (.conjIntro (.conjRight (.conjRight done))
    (.conjIntro (.conjLeft (.conjRight done)) (.conjLeft data))))))))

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
