import TimeTravelZF.BoundaryTableNestedController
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

def liftCommand (k : Nat) (rest : Program 3) : Program 3 :=
  Program.pairCode.apply₂ (.zero 3) (Program.pairCode.apply₂ (.zero 3)
    ((Command.expandCode k).apply₂ regPart rest))

def liftEq (k : Nat) (rest : Program 3) (i v x g : Term n) :
    Proof Δ (.eq (.ternary (liftCommand k rest) i (pair v x) g)
      (Batch.Mixed.original (.binary (Command.expandCode k) v (.ternary rest i (pair v x) g)))) := by
  let ys := Generate.triple i (pair v x) g
  exact binaryComp .pairCode (.zero 3) _ ys (.equation (.zero ys))
    (binaryComp .pairCode (.zero 3) _ ys (.equation (.zero ys))
      (binaryComp (Command.expandCode k) regPart rest ys
        (regEq i g (.refl (pair v x))) (.refl _)))

def localStep (k : Nat) (policy : Program 3) (g i t : Term n) :=
  let v := Batch.Mixed.reg k policy g i
  let j := Term.unary .succ i
  Formula.conj (Inputs.passes (Batch.Mixed.check k policy) j g)
    (.conj (.eq (Batch.Mixed.reg k policy g j) (Generate.compute k (fst g) v t))
      (History.transition k (header g) (Batch.Mixed.now k policy g i)
        (Batch.Mixed.now k policy g j) (Generate.raw t)))

def accept (prior : Proof Δ (Inputs.passes (Batch.Mixed.check k policy) i g))
    (cmd : Proof Δ (.eq (Batch.Mixed.action k policy g i) (Batch.Mixed.original t)))
    (ok : Proof Δ (Batch.standardGuard k (fst g) (Batch.Mixed.reg k policy g i) t)) :
    Proof Δ (localStep k policy g i t) := by
  have eq := Proof.refl (Δ := Δ) (Batch.Mixed.reg k policy g i)
  have permitted := Batch.Mixed.originalOK eq cmd ok
  have next := (Batch.Mixed.succEq k policy g i).eqTrans
    ((Batch.Mixed.originalEq eq cmd k (fst g)).eqTrans (Generate.updateEq _ _ _ _))
  exact .conjIntro ((Inputs.yes (Batch.Mixed.give (policy := policy) (i := i) (g := g) permitted)).eqTrans prior)
    (.conjIntro next (generatedStep next ok))

def ordinary (q : Proof Δ (.eq (saved k init emit decide g i) x))
    (prior : Proof Δ (Inputs.passes (Batch.Mixed.check k (strategy k init emit decide)) i g))
    (cmd : let v := Batch.Mixed.reg k (strategy k init emit decide) g i
      Proof Δ (.eq (.ternary emit i (pair v x) g) (Batch.Mixed.original t)))
    (ok : Proof Δ (Batch.standardGuard k (fst g) (Batch.Mixed.reg k (strategy k init emit decide) g i) t)) :
    let policy := strategy k init emit decide
    let v := Batch.Mixed.reg k policy g
    Proof Δ (.conj (localStep k policy g i t)
      (.eq (saved k init emit decide g (.unary .succ i))
        (.ternary decide (pair i (v i)) (pair (v (.unary .succ i)) x) g))) := by
  have e := output q
  exact .conjIntro (accept prior ((Proof.conjLeft e).eqTrans cmd) ok) (.conjRight e)

def ordinaryInPRA (k : Nat) (init : Program 1) (emit decide : Program 3) :
    let policy := strategy k init emit decide
    let v := Batch.Mixed.reg (n := 4) k policy (.var 3)
    Proof (n := 0) [] (.all (.all (.all (.all
      (.imp (.eq (saved k init emit decide (.var 3) (.var 2)) (.var 1))
      (.imp (Inputs.passes (Batch.Mixed.check k policy) (.var 2) (.var 3))
      (.imp (.eq (.ternary emit (.var 2) (pair (v (.var 2)) (.var 1)) (.var 3))
        (Batch.Mixed.original (.var 0)))
      (.imp (Batch.standardGuard k (fst (.var 3)) (v (.var 2)) (.var 0))
      (.conj (localStep k policy (.var 3) (.var 2) (.var 0))
        (.eq (saved k init emit decide (.var 3) (.unary .succ (.var 2)))
          (.ternary decide (pair (.var 2) (v (.var 2))) (pair (v (.unary .succ (.var 2))) (.var 1))
            (.var 3)))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro (.impIntro (.impIntro (ordinary
    (.logical (.premise (.succ (.succ (.succ .zero))))) (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))))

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
