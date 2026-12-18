import TimeTravelZF.BoundaryTableNestedLoop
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

namespace Join

def miss {j : Nat} (ne : 2 ≠ j) (u v l r : Term n)
    (cell : Proof Δ (.eq x (TreeScan.terminal a b ctx))) :
    Proof Δ (Formula.eq x (Stock.cellTerm (.numeral j) u v l r)).neg := by
  let other := Stock.cellTerm (.numeral j) u v l r
  apply Proof.impIntro
  have eq := (PRA.under (Formula.eq x other) cell).symmEq.eqTrans (Proof.logical (.premise .zero))
  have tags := mapOne .leftCode (mapOne .leftCode (mapOne .pred eq))
  exact .impElim (Anchor.distinct _ _ ne)
    ((kind _ _ _ _ _).symmEq.eqTrans (tags.eqTrans (kind _ _ _ _ _)))

def leftAt (x w xs ctx cs : Term n) :=
  let d := TreeScan.argument x
  Annotation.left (note (joinKey w ctx xs cs (fst d) (snd d)))

def command (pc w xs cs log shelf : Term n)
    (h : Proof Δ (TreeScan.enabled splitRule scanner x ctx)) :
    let d := TreeScan.argument x
    Proof Δ (.eq (.unary selectCode (branch pc x w ctx xs cs log shelf))
      (requestFor pc x w ctx xs cs log shelf (fst d) (snd d))) := by
  have cell := Proof.conjLeft (terminalElim h)
  exact (selectEq _ _ _ _ _ _ _ _).eqTrans
    ((Path.no (miss (j := 3) (by decide) _ _ _ _ cell) _ _).eqTrans
    ((Path.no (miss (j := 0) (by decide) _ _ _ _ cell) _ _).eqTrans
    ((Path.no (miss (j := 1) (by decide) _ _ _ _ cell) _ _).eqTrans
    ((Path.no (miss (j := 1) (by decide) _ _ _ _ cell) _ _).eqTrans (Path.yes cell _ _)))))

def service (pc log shelf : Term n)
    (h : Proof Δ (TreeScan.enabled splitRule scanner x ctx))
    (zero : Proof Δ (.eq (leftAt x w xs ctx cs) .zero)) :
    Proof Δ (.eq (.unary selectCode (branch pc x w ctx xs cs log shelf))
      (waiting (Control.callState (context ctx (fst (TreeScan.argument x)) (snd (TreeScan.argument x))) (trees w ctx xs cs (fst (TreeScan.argument x)) (snd (TreeScan.argument x))) (targetJoin (fst (TreeScan.argument x)) (snd (TreeScan.argument x))) log shelf) (branch pc x w ctx xs cs log shelf))) :=
  (command _ _ _ _ _ _ h).eqTrans
    ((mapThree .ifZero zero (.refl _) (.refl _)).eqTrans (zeroBranch _ _))

def afterSplit (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (p i table x log w xs ctx cs shelf : Term n) :=
  let d := TreeScan.argument x
  let a := fst d
  let b := snd d
  arrivalAt k init rest decide scanner p i table (targetJoin a b) log
    (context ctx a b) (trees w ctx xs cs a b) shelf

def enterSplit
    (old : Proof Δ (state k init rest decide scanner p i table pc x log w xs ctx cs shelf))
    (enabled : Proof Δ (TreeScan.enabled splitRule scanner x ctx))
    (nz : Proof Δ (nonzeroTerm (leftAt x w xs ctx cs))) :
    Proof Δ (afterSplit k init rest decide scanner p i table x log w xs ctx cs shelf) := by
  let d := TreeScan.argument x
  let f := targetJoin (fst d) (snd d)
  have start := Proof.conjLeft old
  have archive := Proof.conjRight old
  have extra := Proof.conjRight archive
  have hits := Proof.conjRight (terminalElim enabled)
  have src := Proof.conjRight (Proof.conjRight start)
  have env := Proof.conjRight (Proof.conjRight src)
  have rows := Proof.conjRight (Proof.conjRight env)
  have pairTree := assemble (Proof.conjLeft rows) (Links.memberBridge (Proof.conjLeft hits))
    (Links.memberBridge (Proof.conjLeft (Proof.conjRight hits)))
  have deny := memTail f (Links.memberBridge (Proof.conjRight (Proof.conjRight hits)))
  exact fire (.conjLeft start) pairTree (.conjLeft (.conjRight rows)) (.conjLeft archive)
    (.conjLeft extra) (memHead f ctx) deny nz
    ((Proof.conjRight extra).eqTrans ((command _ _ _ _ _ _ enabled).eqTrans
      ((mapThree .ifZero (.impElim (zeroCases _) nz) (.refl _) (.refl _)).eqTrans (succBranch _ _ _))))

def splitStepInPRA (k : Nat) (init : Program 1) (rest decide scanner : Program 3) :
    Proof (n := 0) [] ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .imp
      (state k init rest decide scanner (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))
      (.imp (TreeScan.enabled splitRule scanner (.var 6) (.var 2))
      (.imp (nonzeroTerm (leftAt (.var 6) (.var 4) (.var 3) (.var 2) (.var 1)))
        (afterSplit k init rest decide scanner (.var 10) (.var 9) (.var 8) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro (.impIntro (enterSplit (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))

end Join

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
