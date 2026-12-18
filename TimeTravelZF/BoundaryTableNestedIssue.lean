import TimeTravelZF.BoundaryTableNestedSave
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

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control renaming recover → recoverCurrent

def opened (k : Nat) (driver : Program 3) (g i table pc F l R log w xs ctx ann kids cs shelf : Term n) :=
  let j := Term.unary .succ (.unary .succ i)
  let dst := here k driver g j
  let next := extendedLog k driver g i pc F l log w xs ctx ann kids
  Formula.conj (Inputs.passes (checkCode k (compile k driver)) j g)
    (.conj (Store.holds k (header g).budget table dst.log next (Travel.snoc shelf cs))
    (.conj (rightState k driver g i table pc F l log w xs ctx ann kids cs)
    (.conj (WidthScan.valid R (size (Env.obj w)))
    (.conj (SourceBudget.funds (header g).budget dst.board R)
      (SourceBudget.funds (header g).budget (ChoiceBatch.savedAt k driver g (.unary .succ i) .zero) l)))))

def beginCut (k : Nat) (driver : Program 3) (p i table pc F l R log w xs ctx cs shelf : Term n) :=
  let g := SourceBudget.input k p
  let src := here k driver g i
  let x := cutCell F ctx l R
  Formula.conj (Inputs.passes (checkCode k (compile k driver)) i g)
    (.conj (.eq (inputAt k driver g i) (askDraw (Permanent.roof .zero)))
    (.conj (.eq (inputAt k driver g (.unary .succ i)) (askPair .zero))
    (.conj (Placement.part table pc x)
    (.conj (Ordinary.entry src.board (Travel.Funding.depth x))
    (.conj (covered k p x)
    (.conj (Env.live (width k src.board) (Env.obj w))
    (.conj (WidthScan.valid x (size (Env.obj w)))
    (.conj (active k driver g i table log (size log) w ctx xs cs)
      (Store.holds k (header g).budget table src.log log shelf)))))))))

def finished (k : Nat) (driver : Program 3) (p i table pc F l R log w xs ctx ann kids cs shelf : Term n) :=
  Formula.conj (opened k driver (SourceBudget.input k p) i table pc F l R log w xs ctx ann kids cs shelf)
    (.conj (covered k p l) (covered k p R))

def issue (ann kids : Term n)
    (args : Proof Δ (beginCut k driver p i table pc F l R log w xs ctx cs shelf)) :
    Proof Δ (finished k driver p i table pc F l R log w xs ctx ann kids cs shelf) := by
  let g := SourceBudget.input k p
  let src := here k driver g i
  have ok := Proof.conjLeft args
  have tick := Proof.conjLeft (Proof.conjRight args)
  have cmds := Proof.conjRight (Proof.conjRight args)
  have choose := Proof.conjLeft cmds
  have site := Proof.conjLeft (Proof.conjRight cmds)
  have cost := Proof.conjRight (Proof.conjRight cmds)
  have entry := Proof.conjLeft cost
  have amount := Proof.conjLeft (Proof.conjRight cost)
  have data := Proof.conjRight (Proof.conjRight cost)
  have env := Proof.conjLeft data
  have fit := Proof.conjLeft (Proof.conjRight data)
  have state := Proof.conjRight (Proof.conjRight data)
  have old := Proof.conjLeft state
  have store := Proof.conjRight state
  have funds : Proof Δ (SourceBudget.funds (header g).budget src.board (cutCell F ctx l R)) :=
    .conjIntro entry (extendBound (spare k p amount) (withinNext (withinSelf _)))
  have now := Proof.conjLeft (recoverCurrent ok)
  have ready := ChoiceBatch.prepare now tick choose (.refl _) funds
  have pairStep := Proof.conjLeft (Proof.conjLeft (Proof.conjRight ready))
  have first := (Inputs.yes (giveGuard (.conjLeft (.conjLeft ready)))).eqTrans ok
  have second := (Inputs.yes (giveGuard (.conjLeft pairStep))).eqTrans first
  have call := OrdinaryCall.arm log xs ctx ann kids now tick choose site funds env
  have plan := roofPlan (k := k) (Δ := Δ) (debit src.board)
    (i := .zero) (fitOfGap (zeroAdd _))
  have step := Command.draw now tick (Frame.paid (Ordinary.live entry)) plan
  have eq := Proof.conjRight (Proof.conjRight (Proof.conjRight step))
  have mid : Proof Δ (active k driver g (.unary .succ i) table log (size log) w ctx xs cs) :=
    rows old (fun h => Nested.change (PRA.under _ (.conjLeft eq)) (PRA.under _ (.conjRight eq))
      (Nested.draw .zero .zero .one (.binary (Machine.upperEdges k) (debit src.board) .zero)
        (Nested.pay h)))
  have both := paired pairStep mid (Store.relocate (.conjLeft eq) (Store.growArchive _ store))
  have savedRows := Proof.conjLeft (Proof.conjRight both)
  have liveRows := Proof.conjRight (Proof.conjRight both)
  have parts := WidthScan.cutParts fit
  have budget := Proof.conjRight (Proof.conjRight (Proof.conjRight ready))
  exact .conjIntro (.conjIntro second
    (.conjIntro (save call (.conjLeft both) savedRows)
    (.conjIntro (right call (.conjLeft parts) amount liveRows)
    (.conjIntro (.conjRight (.conjRight parts)) (.conjIntro (.conjRight budget) (.conjLeft budget))))))
    (.conjRight (cut amount))

def issueInPRA (k : Nat) (driver : Program 3) : Proof (n := 0) []
    ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .imp
      (beginCut k driver (.var 14) (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 1) (.var 0))
      (finished k driver (.var 14) (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (issue _ _ (.logical (.premise .zero)))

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
