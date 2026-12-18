import TimeTravelZF.BoundaryTableNestedThinStep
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

def attach (env : Proof Δ (equalEnv w y))
    (tree : Proof Δ (archived k N table p b log bound y f x c)) :
    Proof Δ (Shelf.entry k N table p b log bound w f x c) := by
  have eq := (Parametric.ownerEq tree).symmEq
  have fields := mapOne bindings eq
  exact .conjIntro (Parametric.relabel eq (.refl _) (.refl _) tree)
    (.conjIntro ((Proof.conjLeft env).eqTrans (mapOne .leftCode fields))
      ((Proof.conjRight env).eqTrans (mapOne .rightCode fields)))

def openPair (old : Proof Δ (valid k N table p b log bound w ctx xs cs))
    (hit : Proof Δ (mem ctx (tagTerm 9 d))) :
    Proof Δ (valid k N table p b log bound w (TreeScan.push (fst d) (TreeScan.push (snd d) ctx))
      (splitRows ctx d xs) (splitRows ctx d cs)) := by
  have ticket := Shelf.select old hit
  have env := Proof.conjRight ticket
  have child := Proof.conjRight (Parametric.split (Proof.conjLeft ticket))
  exact add (add old (attach env (.conjRight child))) (attach env (.conjLeft child))

def unpackCmd (pc w xs cs log shelf : Term n)
    (cell : Proof Δ (.eq x (unaryCell 3 (TreeScan.argument x) ctx (lhs x)))) :
    Proof Δ (.eq (.unary selectCode (branch pc x w ctx xs cs log shelf))
      (tagged 7 (unpackBranch pc x w ctx xs cs log shelf))) := by
  let f := TreeScan.argument x
  have noKeep : Proof Δ (Formula.eq x (unaryCell 1 f ctx (lhs x))).neg := by
    apply Proof.impIntro
    have eq := (PRA.under (Formula.eq x (unaryCell 1 f ctx (lhs x))) cell).symmEq.eqTrans
      (Proof.logical (.premise .zero))
    have header := (headEq _ _).symmEq.eqTrans
      ((mapOne .leftCode (mapOne .pred eq)).eqTrans (headEq _ _))
    have data := (pairFields.right _ _).symmEq.eqTrans (rightField header)
    have op := (pairFields.left _ _).symmEq.eqTrans (leftField data)
    have cmp := (headEq _ _).symmEq.eqTrans ((mapOne .leftCode (mapOne .pred op)).eqTrans (headEq _ _))
    exact .impElim (Anchor.distinct 3 1 (by decide)) cmp
  exact (selectEq _ _ _ _ _ _ _ _).eqTrans
    ((Path.no (miss (j := 3) (by decide) _ _ _ _ cell) _ _).eqTrans
    ((Path.no (miss (j := 0) (by decide) _ _ _ _ cell) _ _).eqTrans
    ((Path.no noKeep _ _).eqTrans (Path.yes cell _ _))))

def unpacked (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (p i table pc x log w xs ctx cs shelf : Term n) :=
  let d := TreeScan.argument x
  hereAt k init rest decide scanner p (.unary .succ i) table pc (lhs x) log w
    (splitRows ctx d xs) (TreeScan.push (fst d) (TreeScan.push (snd d) ctx))
    (splitRows ctx d cs) shelf

def unpack
    (old : Proof Δ (hereAt k init rest decide scanner p i table pc x log w xs ctx cs shelf))
    (enabled : Proof Δ (TreeScan.enabled unpackRule scanner x ctx)) :
    Proof Δ (unpacked k init rest decide scanner p i table pc x log w xs ctx cs shelf) := by
  have parts := unpackElim enabled
  have shape := Proof.conjLeft parts
  have hit := Links.memberBridge (Proof.conjLeft (Proof.conjRight parts))
  have frame := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjLeft old))))
  have fit := WidthScan.unpackPart (WidthScan.change shape (.refl _) (Proof.conjLeft (Proof.conjRight frame)))
  exact unaryStep old shape (unpackCmd _ _ _ _ _ _ shape) (fun rows => openPair rows hit)
    fit (.conjRight (.conjRight parts))

def inserted
    (old : Proof Δ (hereAt k init rest decide scanner p i table pc x log w xs ctx cs shelf))
    (enabled : Proof Δ (TreeScan.enabled insertedRule scanner x ctx)) :
    Proof Δ (child k init rest decide scanner p i table pc x log w xs ctx cs shelf) := by
  have details := insertedElim enabled
  have cell := Proof.conjLeft (Proof.conjRight details)
  let t := tl (tl ctx)
  have diag : Proof Δ (Travel.sub t t) := .conjLeft (diagonalLaw.prove diagonalRules t .zero .zero)
  have inc : Proof Δ (Travel.sub (withoutSecond ctx) ctx) :=
    (mapTwo Lists.included (.refl _) (Proof.conjLeft details)).eqTrans
      (subCons (memHead _ _) (Travel.weaken (hd ctx) (Travel.weaken (hd (tl ctx)) diag)))
  have eq : Proof Δ (.eq (TreeScan.argument x) (withoutSecond ctx)) :=
    (mapOne .rightCode (mapOne .pred (mapOne .leftCode (mapOne .rightCode
      (mapOne .leftCode (mapOne .pred cell)))))).eqTrans (cellArgument _ _ _ _ _ _)
  exact step old (cell.eqTrans (mapTwo .nodeCode
    (mapTwo .pairCode (.refl .one) (mapTwo .pairCode (mapTwo .nodeCode (.refl _) eq.symmEq)
      (.refl _))) (.refl _))) ((mapTwo Lists.included eq (.refl _)).eqTrans inc)
    ((mapTwo (TreeScan.checkAt scanner) (.refl _) eq).eqTrans (.conjRight (.conjRight details)))

def unpackLaw (k : Nat) (init : Program 1) (rest decide scanner test : Program 3) : Formula 0 :=
  .all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all ( .imp
    (hereAt k init rest decide scanner (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))
    (.imp (TreeScan.enabled test scanner (.var 6) (.var 2))
      (unpacked k init rest decide scanner (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))


def unpackInPRA (k : Nat) (init : Program 1) (rest decide scanner : Program 3) :
    Proof [] (unpackLaw k init rest decide scanner unpackRule) := by
  unfold unpackLaw
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro (unpack (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))

def insertedInPRA (k : Nat) (init : Program 1) (rest decide scanner : Program 3) :
    Proof [] (law k init rest decide scanner insertedRule) := by
  unfold law
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro (inserted (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))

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
