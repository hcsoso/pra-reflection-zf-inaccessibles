import TimeTravelZF.BoundaryTableNestedInstStep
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

namespace Thin
namespace Books
open Theory.Compile.TowerReplay (rules fromLibrary)

def admit (k : Nat) (h : Proof Δ (TreeScan.provesAt Replace.scanner x ctx)) :
    Proof Δ (TreeScan.provesAt (rules k) x ctx) :=
  fromLibrary k (Library.promote h)

def beginZF (rest decide : Program 3)
    (h : Proof Δ (.eq (.unary (Theory.refute 0) p) .one)) :
    Proof Δ (Seed.opening 0 rest decide (rules 0) p) := by
  have checked := Theory.Compile.refutationValid 0 h
  exact Seed.openEmpty rest decide (admit 0 (.conjLeft checked)) (.conjRight checked)

def beginInPRA (rest decide : Program 3) : Proof (n := 0) []
    (.all (.imp (.eq (.unary (Theory.refute 0) (.var 0)) .one)
      (Seed.opening 0 rest decide (rules 0) (.var 0)))) :=
  .allIntro (.impIntro (beginZF rest decide assumeEq))

/-- A cut from the ordinary scanner gives two admitted children.
The scheduler and its history log use the same enlarged scanner. -/
def promoteCut (k : Nat) (h : Proof Δ (TreeScan.enabled cutRule Replace.scanner x ctx)) :
    Proof Δ (TreeScan.enabled cutRule (rules k) x ctx) := by
  have data := cutElim (rule := Replace.scanner) (x := x) (g := ctx) (.conjLeft h) (.conjRight h)
  have kids := Proof.conjRight data
  have left := TreeScan.recover (admit k (Proof.conjLeft kids))
  have right := TreeScan.recover (admit k (Proof.conjRight kids))
  exact .conjIntro (.conjLeft h) ((cutTest x _ _ _ _ _ _ (.refl _) (.conjLeft h)
    (.refl _) (.refl _)).intro (.conjIntro (.conjLeft data) (.conjIntro (.conjLeft left)
      (.conjIntro (.conjLeft right) (.conjIntro (.conjRight left) (.conjRight right))))))

def enterRoot
    (old : Proof Δ (hereAt k init rest decide (rules k) p i table pc x log w xs ctx cs shelf))
    (cell : Proof Δ (.eq x (unaryCell 1 h ctx l)))
    (sub : Proof Δ (Travel.sub h ctx))
    (proof : Proof Δ (TreeScan.provesAt Library.rule l h)) :
    Proof Δ (child k init rest decide (rules k) p i table pc x log w xs ctx cs shelf) := by
  have eq : Proof Δ (.eq (TreeScan.argument x) h) :=
    (mapOne .rightCode (mapOne .pred (mapOne .leftCode (mapOne .rightCode
      (mapOne .leftCode (mapOne .pred cell)))))).eqTrans (cellArgument _ _ _ _ _ _)
  have body : Proof Δ (.eq (lhs x) l) :=
    (mapOne .leftCode (mapOne .rightCode (mapOne .pred cell))).eqTrans (cellLeft _ _ _ _ _)
  exact Thin.step old (cell.eqTrans (mapTwo .nodeCode
    (mapTwo .pairCode (.refl .one) (mapTwo .pairCode (mapTwo .nodeCode (.refl _) eq.symmEq)
      (.refl _))) (mapTwo .pairCode body.symmEq (.refl _))))
    ((mapTwo Lists.included eq (.refl _)).eqTrans sub)
    ((mapTwo (TreeScan.checkAt (rules k)) body eq).eqTrans (fromLibrary k proof))

def closed {A : Aux.F} (d : Aux.Replay.Numeric.Source.Closed A) (j : Nat) (lt : j < 13)
    (same : Library.book j = Library.closed d)
    (old : Proof Δ (hereAt k init rest decide (rules k) p i table pc x log w xs ctx cs shelf))
    (en : Proof Δ (TreeScan.enabled (ClosedUse.rule d) Replace.scanner x ctx)) :
    Proof Δ (child k init rest decide (rules k) p i table pc x log w xs ctx cs shelf) := by
  have info := ClosedUse.elim d en
  exact enterRoot old (.conjLeft info) (subCons (Links.memberBridge (.conjRight info)) (subNil ctx))
    (Library.closedRoot d j lt same)

def saved (d : Replace.Saved) (j : Nat) (lt : j < 13)
    (same : Library.book j = Library.saved d)
    (old : Proof Δ (hereAt k init rest decide (rules k) p i table pc x log w xs ctx cs shelf))
    (en : Proof Δ (TreeScan.enabled d.gateP Replace.scanner x ctx)) :
    Proof Δ (child k init rest decide (rules k) p i table pc x log w xs ctx cs shelf) := by
  have info := d.elim en
  exact enterRoot old (.conjLeft info) (Links.subsetBridge d.gamma.length (.conjRight info))
    (Library.savedRoot d j lt same)

def law (k : Nat) (init : Program 1) (rest decide test : Program 3) : Formula 0 :=
  .all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all ( .imp
    (hereAt k init rest decide (rules k) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))
    (.imp (TreeScan.enabled test Replace.scanner (.var 6) (.var 2))
      (child k init rest decide (rules k) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))


def closedInPRA (k : Nat) (init : Program 1) (rest decide : Program 3)
    {A : Aux.F} (d : Aux.Replay.Numeric.Source.Closed A) (j : Nat) (lt : j < 13)
    (same : Library.book j = Library.closed d) :
    Proof [] (law k init rest decide (ClosedUse.rule d)) := by
  unfold law
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro (closed d j lt same (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))

def savedInPRA (k : Nat) (init : Program 1) (rest decide : Program 3)
    (d : Replace.Saved) (j : Nat) (lt : j < 13) (same : Library.book j = Library.saved d) :
    Proof [] (law k init rest decide d.gateP) := by
  unfold law
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro (saved d j lt same (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))

def axiomInPRA (k : Nat) (init : Program 1) (rest decide : Program 3) (j : Nat) (lt : j < 7) :
    Proof [] (law k init rest decide (ClosedUse.rule (Ax.leaf j))) :=
  closedInPRA k init rest decide (Ax.leaf j) (j+6) (by omega) rfl

open Aux.Replay.Numeric.Source.Clause (symmClosed congrClosed)

def diagonalInPRA (k : Nat) (init : Program 1) (rest decide : Program 3) :
    Proof [] (law k init rest decide (ClosedUse.rule Source.diagonalLeaf)) :=
  closedInPRA k init rest decide Source.diagonalLeaf 0 (by decide) rfl

def symmetryInPRA (k : Nat) (init : Program 1) (rest decide : Program 3) :
    Proof [] (law k init rest decide (ClosedUse.rule symmClosed)) :=
  closedInPRA k init rest decide symmClosed 1 (by decide) rfl

def congrEqInPRA (k : Nat) (init : Program 1) (rest decide : Program 3) :
    Proof [] (law k init rest decide (ClosedUse.rule (congrClosed .eq))) :=
  closedInPRA k init rest decide (congrClosed .eq) 2 (by decide) rfl

def congrMemInPRA (k : Nat) (init : Program 1) (rest decide : Program 3) :
    Proof [] (law k init rest decide (ClosedUse.rule (congrClosed .mem))) :=
  closedInPRA k init rest decide (congrClosed .mem) 3 (by decide) rfl

def rawInPRA (k : Nat) (init : Program 1) (rest decide : Program 3) :
    Proof [] (law k init rest decide Replace.rawBook.gateP) :=
  savedInPRA k init rest decide Replace.rawBook 4 (by decide) rfl

def joinInPRA (k : Nat) (init : Program 1) (rest decide : Program 3) :
    Proof [] (law k init rest decide Replace.joinBook.gateP) :=
  savedInPRA k init rest decide Replace.joinBook 5 (by decide) rfl

end Books

end Thin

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
