import TimeTravelZF.BoundaryTableNestedBankSpanBirth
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

namespace Span

def pageTest (k : Nat) : Program 2 := Inputs.Test.code (board k (.var 0))
def pages (k : Nat) (p : Term n) := Entries.allAt (pageTest k) p .zero
def state (k : Nat) (p b : Term n) :=
  Formula.conj (board k b) (.conj (pages k p) (Inputs.inRange p two))

theorem substBoard {m : Nat} (σ : Fin n → Term m) (k : Nat) (b : Term n) :
    (board k b).subst σ = board k (b.subst σ) := by
  simp only [board,Inputs.passes,Inputs.bad,width,Formula.subst,Term.subst_binary,
    Term.subst_unary,Term.subst_zero]

def verify (k : Nat) (b : Term n) :
    Inputs.Test.Reflects (Path.binaryArgs b .zero) (pageTest k) (board k b) := by
  have free : QuantifierFree (board k (.var 0) (n := 2)) := .eq _ _
  have ok := Inputs.Test.correct (Path.binaryArgs b .zero) free
  rw [substBoard] at ok
  exact ok

def page (all : Proof Δ (pages k p)) (hit : Proof Δ (Travel.slot p i u)) :
    Proof Δ (board k u) :=
  (verify k u).take (Entries.get all hit)

def movePages (eq : Proof Δ (.eq q p)) (old : Proof Δ (pages k p)) :
    Proof Δ (pages k q) :=
  (mapTwo (Inputs.check (Entries.step (pageTest k))) (mapOne Lists.size eq)
    (mapTwo .pairCode eq (.refl _))).eqTrans old

def save (all : Proof Δ (pages k p)) (ok : Proof Δ (board k b)) :
    Proof Δ (pages k (savedPage p b)) :=
  movePages (extendEq _ _).symmEq (Entries.append all ((verify _ _).give ok))

def replace (pe : Proof Δ (.eq q p)) (be : Proof Δ (.eq u b)) (old : Proof Δ (state k p b)) :
    Proof Δ (state k q u) :=
  .conjIntro (changing (mapOne .leftCode be) (mapOne .rightCode (mapOne .leftCode
    (mapOne .rightCode be))) (.conjLeft old))
    (.conjIntro (movePages pe (.conjLeft (.conjRight old)))
      (replaceBound (mapOne Lists.size pe.symmEq) (.refl _) (.conjRight (.conjRight old))))

def debitState (old : Proof Δ (state k p b)) : Proof Δ (state k p (debit b)) :=
  .conjIntro (changing (pairFields.left _ _) (mapOne .rightCode (leftField (pairFields.right _ _)))
    (.conjLeft old)) (.conjRight old)

def controlsState (t : Term n) (old : Proof Δ (state k p (Target.body d g m s))) :
    Proof Δ (state k p (Target.body d g m t)) :=
  .conjIntro (changing ((pairFields.left _ _).eqTrans (pairFields.left _ _).symmEq)
    (mapOne .rightCode ((leftField (pairFields.right _ _)).eqTrans
      (leftField (pairFields.right _ _)).symmEq)) (.conjLeft old)) (.conjRight old)

def appendState (N c i f e : Term n) (old : Proof Δ (state k p b)) :
    Proof Δ (state k (savedPage p b) (afterBirth k N p b c (tag i f e))) := by
  have past := Proof.conjRight (Proof.conjRight old)
  exact .conjIntro (afterSeed _ _ _ _ _ (.conjLeft old) past)
    (.conjIntro (save (.conjLeft (.conjRight old)) (.conjLeft old))
      (replaceBound (Target.appendSize _ _).symmEq (.refl _) (withinNext past)))

def travel (hit : Proof Δ (Travel.slot p i u)) (q : Term n) (old : Proof Δ (state k p b)) :
    Proof Δ (state k p (Merge.output k u b q)) :=
  .conjIntro (paste q (page (.conjLeft (.conjRight old)) hit) (.conjLeft old)) (.conjRight old)

def seriesState (N i : Term n) (len : Nat) (old : Proof Δ (state k p b)) :
    Proof Δ (state k (Series.logAt k N p b i len) (Series.body k N p b i len)) := by
  induction len with
  | zero => exact old
  | succ j ih => exact appendState N (Series.flag j) i .one _ ih

end Span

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
