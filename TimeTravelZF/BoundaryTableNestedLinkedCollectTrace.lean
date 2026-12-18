import TimeTravelZF.BoundaryTableNestedLinkedBookCollectFunds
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

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (cutGrade)

namespace Schedule

namespace Controller
variable {emit : Program 3}

namespace Block
def beginCollect (v z y : Term n) :=
  tagged 11 (pair v (pair .zero (pair (sendLink z) y)))

def endCollect (k : Nat) (policy : Program 3) (g i z y : Term n) :=
  let v := fun j => Batch.Mixed.reg k policy g (Ordinary.bump j i)
  tagged 14 (pair (v 3) (pair (v 2) (pair (v 1) (pair (v 0)
    (pair .zero (pair (sendLink z) y))))))

def collectExit (k : Nat) (init : Program 1) (rest decide : Program 3) (g i : Term n) :=
  tagged 14 (pair (Batch.Mixed.reg k (policyAt k init rest decide) g (Ordinary.bump 3 i))
    (snd (queued k init rest decide g (Ordinary.bump 2 i))))

def collectOps (k : Nat) (policy driver : Program 3) (g i z : Term n) :=
  let t := Ordinary.bump 2 i
  Formula.conj (Batch.Mixed.atPair k policy g i)
    (.conj (Batch.Mixed.atPair k policy g (.unary .succ i))
    (.conj (Batch.Mixed.atCall k policy driver g t)
      (.eq (.ternary driver t (Batch.Mixed.reg k policy g t) g) (sendLink z))))

def traceCollect (q : Proof Δ (.eq (queued k init rest decide g i)
    (beginCollect (Batch.Mixed.reg k (policyAt k init rest decide) g i) z y))) :
    let policy := policyAt k init rest decide
    Proof Δ (.conj (collectOps k policy (callAt k init rest decide) g i z)
      (.eq (collectExit k init rest decide g i) (endCollect k policy g i z y))) := by
  let policy := policyAt k init rest decide
  let v := fun j => Batch.Mixed.reg k policy g (Ordinary.bump j i)
  have h₁ := output q
  have q₂ := (Proof.conjRight h₁).eqTrans (go11 _ _ _ _ _)
  have h₂ := output q₂
  have q₃ := (Proof.conjRight h₂).eqTrans (go12 _ _ _ _ _)
  have h₃ := output q₃
  have one := (Proof.conjLeft h₁).eqTrans ((on11 _ _ _ _ _ _).eqTrans (roofEq _ _ _ _))
  have two := (Proof.conjLeft h₂).eqTrans ((on12 _ _ _ _ _ _).eqTrans (roofEq _ _ _ _))
  let j := Ordinary.bump 2 i
  have call := readCall (k := k) (init := init) (rest := rest) (decide := decide) (i := j) q₃
  have eq := call.eqTrans (targetEq _ _ _ _ _ _ _ _ _)
  let ys := Generate.triple j (v 2) g
  have out := binaryComp (Command.expandCode k) (.proj 1) (callAt k init rest decide) ys
    (.equation (.proj 1 ys)) call
  have last := (Proof.conjLeft h₃).eqTrans ((on13 _ _ _ _ _ _).eqTrans ((liftEq _ _ _ _ _ _).eqTrans
    (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _) out.symmEq))))
  exact .conjIntro (.conjIntro one (.conjIntro two (.conjIntro last eq)))
    (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _) (rightField q₃)))

end Block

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
