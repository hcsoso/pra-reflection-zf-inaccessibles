import TimeTravelZF.BoundaryTableNestedEnter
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

def arrivalAt (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (p i table f log ctx cs shelf : Term n) :=
  let z := selectedKey ctx cs f
  let N := (header (SourceBudget.input k p)).budget
  state k init rest decide scanner p (.unary .succ i) table (.unary .succ (counter (note z)))
    (Annotation.left (note z)) log (target ctx cs f)
    (TreeScan.push (ProofTree.Move.proofAt (liveTree k N ctx cs f)) (savedXs z))
    (TreeScan.push (source z) (savedCtx z))
    (TreeScan.push (returnedTree k N ctx cs f) (savedTrees shelf z)) shelf

def fire
    (checked : Proof Δ (Inputs.passes (checkCode k (compile k (driverCode k init rest decide))) i (SourceBudget.input k p)))
    (active : Proof Δ (Shelf.active k (driverCode k init rest decide) (SourceBudget.input k p) i table log (size log) w ctx xs cs))
    (store : Proof Δ (Store.holds k (header (SourceBudget.input k p)).budget table
      (here k (driverCode k init rest decide) (SourceBudget.input k p) i).log log shelf))
    (saved : Proof Δ (holds k scanner p log))
    (grade : Proof Δ (reserve k (driverCode k init rest decide) p i))
    (hit : Proof Δ (mem ctx f)) (deny : Proof Δ (mem ctx (Exit.neg f)))
    (nz : Proof Δ (nonzeroTerm (Annotation.left (note (selectedKey ctx cs f)))))
    (q : Proof Δ (.eq (queue k init rest decide (SourceBudget.input k p) i) (Control.callState ctx cs f log shelf))) :
    Proof Δ (arrivalAt k init rest decide scanner p i table f log ctx cs shelf) := by
  have cmds := clashTrace q
  have now := Proof.conjLeft (recoverCurrent checked)
  have price := Carrier.sufficient true (Carrier.actualCredit (Proof.conjLeft (book active deny nz)))
    (Carrier.fundFromTree true (selectedSurplus active deny) grade)
  have done := Carrier.advance active deny hit nz checked now
    (Proof.conjLeft cmds) (.conjLeft price) (.conjRight price) store
  have proof := SourceLog.restore active saved deny nz done
  have receipt := Proof.conjLeft (Proof.conjRight (Proof.conjLeft (Proof.conjLeft done)))
  have arrival := Proof.conjLeft receipt
  have grade := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight arrival)))
  have level := grade.eqTrans (Carrier.valueEq true)
  exact .conjIntro proof (.conjIntro saved
    (.conjIntro (replaceBound level.symmEq (.refl _) (withinSelf _)) (.conjRight cmds)))

def atLeft (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (p i table x log ctx cs shelf : Term n) :=
  arrivalAt k init rest decide scanner p i table (TreeScan.argument x) log ctx cs shelf

def enterLeft
    (old : Proof Δ (state k init rest decide scanner p i table pc x log w xs ctx cs shelf))
    (enabled : Proof Δ (TreeScan.enabled clashRule scanner x ctx))
    (nz : Proof Δ (nonzeroTerm (Annotation.left (note (selectedKey ctx cs (TreeScan.argument x)))))) :
    Proof Δ (atLeft k init rest decide scanner p i table x log ctx cs shelf) := by
  have start := Proof.conjLeft old
  have archive := Proof.conjRight old
  have extra := Proof.conjRight archive
  have hits := Proof.conjRight (clashElim enabled)
  have deny := Links.memberBridge (Proof.conjRight hits)
  have src := Proof.conjRight (Proof.conjRight start)
  have env := Proof.conjRight (Proof.conjRight src)
  have rows := Proof.conjRight (Proof.conjRight env)
  have active := Proof.conjLeft rows
  have checked := Proof.conjLeft start
  exact fire checked active (.conjLeft (.conjRight rows)) (.conjLeft archive) (.conjLeft extra)
    (Links.memberBridge (Proof.conjLeft hits)) deny nz
    ((Proof.conjRight extra).eqTrans (clashCommand pc w xs log shelf enabled nz))

def cutStepInPRA (k : Nat) (init : Program 1) (rest decide scanner : Program 3) :
    Proof (n := 0) [] ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .imp
      (state k init rest decide scanner (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))
      (.imp (TreeScan.enabled cutRule scanner (.var 6) (.var 2))
        (atRight k init rest decide scanner (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro (enterRight (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))

def clashStepInPRA (k : Nat) (init : Program 1) (rest decide scanner : Program 3) :
    Proof (n := 0) [] ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .imp
      (state k init rest decide scanner (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))
      (.imp (TreeScan.enabled clashRule scanner (.var 6) (.var 2))
      (.imp (nonzeroTerm (Annotation.left (note (selectedKey (.var 2) (.var 1) (TreeScan.argument (.var 6))))))
        (atLeft k init rest decide scanner (.var 10) (.var 9) (.var 8) (.var 6) (.var 5) (.var 2) (.var 1) (.var 0)))))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro (.impIntro (enterLeft (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))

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
