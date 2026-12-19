import TimeTravelZF.BoundaryTableNestedBankRun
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

namespace BankTrace

/-- At a fixed index, every bank label comes from the third page. -/
def unique (L t : Term n) := Formula.imp (Travel.slot L t Ledger.bank) (.eq t two)

def relocate (e : Proof Δ (.eq L p)) (h : Proof Δ (unique p t)) :
    Proof Δ (unique L t) :=
  .impIntro (.impElim (PRA.under _ h) (replaceSlot (PRA.under _ e.symmEq) assumeEq))

def extendOne (old : Proof Δ (unique L t))
    (last : Proof Δ (.imp (.eq x Ledger.bank) (.eq (size L) two))) :
    Proof Δ (unique (Travel.snoc L x) t) := by
  let A := Travel.slot (Travel.snoc L x) t Ledger.bank
  have hit : Proof (A :: Δ) A := assumeEq
  refine .impIntro (casesOf (Internal.compare t (size L)) ?_ ?_)
  · let B := Internal.lower t (size L)
    have le := Sequence.Coverage.leLast (Grid.inside hit)
    have e := PairRange.antisymm (PRA.under B le) assumeEq
    have same := (mapTwo Lists.lookup (.refl (Travel.snoc L x)) e.symmEq).eqTrans (Travel.Birth.last _ _)
    exact e.symmEq.eqTrans (.impElim (PRA.under B (PRA.under A last))
      ((Inputs.value same).symmEq.eqTrans (Inputs.value (PRA.under B hit))))
  · let B := upper t (size L)
    have before := Inputs.available (g := L) (i := t) (Δ := B :: A :: Δ) (PairRange.strictBound assumeEq)
    have same := (Inputs.value (Travel.Birth.keep x before)).symmEq.eqTrans (Inputs.value (PRA.under B hit))
    exact .impElim (PRA.under B (PRA.under A old)) (before.eqTrans (mapOne .succ same))

def addPage (old : Proof Δ (unique L t))
    (last : Proof Δ (.imp (.eq x Ledger.bank) (.eq (size L) two))) :
    Proof Δ (unique (savedPage L x) t) :=
  relocate (extendEq _ _).symmEq (extendOne old last)

def notBank {R₀ : Formula n} : Proof Δ (.imp (.eq .zero Ledger.bank) R₀) :=
  .impIntro (.absurd (.impElim (nodeLive _ _) (Proof.symmEq assumeEq)))

def otherTag {R₀ : Formula n} {j : Nat} (ne : j ≠ 2) :
    Proof Δ (.imp (.eq (tagTerm j x) Ledger.bank) R₀) :=
  .impIntro (.impElim (ProofTree.inactive (i := j) (j := 2) ne)
    ((Ledger.headEqOf assumeEq).eqTrans (headEq _ _)))

def emptyUnique (t : Term n) : Proof Δ (unique .zero t) :=
  .impIntro (.impElim notBank ((Env.empty _).symmEq.eqTrans (Inputs.value assumeEq)))

def seedUnique (t : Term n) : Proof Δ (unique seedTags t) := by
  have base : Proof Δ (unique BankSeed.labels t) :=
    addPage (addPage (addPage (emptyUnique t) notBank) notBank) (.impIntro (tickTwo _ _))
  exact addPage (addPage (addPage (addPage base notBank) notBank) notBank) notBank

def padUnique (d : Nat) (old : Proof Δ (unique L t)) :
    Proof Δ (unique (padLabels L d) t) := by
  induction d with
  | zero => exact old
  | succ d ih => exact extendOne ih notBank

def selectUnique (z : Term n) (l : Proof Δ (unique L t)) (r : Proof Δ (unique R t)) :
    Proof Δ (unique (.ternary .ifZero z L R) t) := by
  refine Orient.split (.eq z .zero) ?_ ?_
  · exact relocate (selectZero _ _ assumeEq) (PRA.under _ l)
  · exact relocate (selectLive _ _ (.logical (.premise .zero))) (PRA.under _ r)

def safeLabel (y : Term n) := Term.ternary .ifZero y .zero (tagTerm 1 (tl y))

def originLabel (eq : Proof Δ (.eq y (Support.Check.Origin.label c x))) :
    Proof Δ (.eq (safeLabel y) (Support.Check.Origin.label c x)) :=
  (selectLive _ _ (liveEq eq.symmEq (nodeLive _ _))).eqTrans
    (mapTwo .nodeCode (.refl _) ((Ledger.tailEqOf eq).eqTrans (tailEq _ _)))

def safeUnique (y : Term n) (old : Proof Δ (unique L t)) :
    Proof Δ (unique (Travel.snoc L (safeLabel y)) t) := by
  refine extendOne old (Orient.split (.eq y .zero) ?_ ?_)
  · have eq := selectZero .zero (tagTerm 1 (tl y)) (Δ := Formula.eq y .zero :: Δ) (x := y) assumeEq
    exact .impIntro (.impElim notBank ((PRA.under _ eq.symmEq).eqTrans assumeEq))
  · have eq := selectLive .zero (tagTerm 1 (tl y)) (Δ := nonzeroTerm y :: Δ)
      (x := y) (.logical (.premise .zero))
    exact .impIntro (.impElim (otherTag (j := 1) (by decide)) ((PRA.under _ eq.symmEq).eqTrans assumeEq))

end BankTrace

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
