import TimeTravelZF.BoundaryTableNestedBankRowBirth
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

namespace RowAnchor
def pageTest (k : Nat) : Program 2 := Inputs.Test.code (board k (.var 1) (.var 0))
def pages (k : Nat) (labels p : Term n) := Entries.allAt (pageTest k) p labels

def state (k : Nat) (labels p b : Term n) :=
  Formula.conj (Identity.state k p b) (.conj (Inputs.inRange p .zero)
    (.conj (.eq (size labels) (size p)) (.conj (board k labels b) (pages k labels p))))

theorem freeState (k : Nat) (labels p b : Term n) : QuantifierFree (state k labels p b) :=
  .conj (.conj (.conj (.eq _ _) (.eq _ _)) (.eq _ _))
    (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))))

theorem substBoard {m : Nat} (σ : Fin n → Term m) (k : Nat) (labels b : Term n) :
    (board k labels b).subst σ = board k (labels.subst σ) (b.subst σ) := by
  simp only [board,allRows,Travel.Birth.count,Travel.dots,snapshot,archive,Prefix.Check.paged,
    Prefix.Check.body,Prefix.Check.entries,Travel.mapped,Grid.indices,parts,controls,width,
    Inputs.passes,Inputs.bad,size,pair,fst,snd,Formula.subst,Term.subst_binary,Term.subst_unary,
    Term.subst_zero]

theorem substState {m : Nat} (σ : Fin n → Term m) (k : Nat) (labels p b : Term n) :
    (state k labels p b).subst σ = state k (labels.subst σ) (p.subst σ) (b.subst σ) := by
  simp only [state,Formula.subst,Prefix.Check.stateSubst,Inputs.inRange,Internal.lower,
    substBoard,pages,Entries.allAt,Inputs.passes,Inputs.bad,size,pair,Term.subst_binary,
    Term.subst_unary,Term.subst_zero]

def verify (k : Nat) (labels b : Term n) :
    Inputs.Test.Reflects (Path.binaryArgs b labels) (pageTest k) (board k labels b) := by
  have free : QuantifierFree (board k (.var 1) (.var 0) (n := 2)) := .eq _ _
  have ok := Inputs.Test.correct (Path.binaryArgs b labels) free
  rw [substBoard] at ok
  exact ok

def page (all : Proof Δ (pages k labels p)) (hit : Proof Δ (Travel.slot p i u)) :
    Proof Δ (board k labels u) :=
  (verify k labels u).take (Entries.get all hit)

def grow (more : Ledger.Extends labels L) (old : Proof Δ (state k labels p b)) :
    Proof Δ (.conj (board k L b) (pages k L p)) := by
  have id := Proof.conjLeft old
  have rest := Proof.conjRight old
  have pos := Proof.conjLeft rest
  have len := Proof.conjLeft (Proof.conjRight rest)
  have both := Proof.conjRight (Proof.conjRight rest)
  refine .conjIntro (longer more len pos (.conjLeft id) (.conjLeft both)) (Entries.build (.impIntro ?_))
  have hit := Inputs.available (g := p) (Δ := Inputs.inRange p
    (Inputs.witness (Entries.step (pageTest k)) (size p) (pair p L)) :: Δ) assumeEq
  exact (verify _ _ _).give (longer more (PRA.under _ len) (PRA.under _ pos)
    (Identity.page (PRA.under _ (.conjRight id)) hit) (page (PRA.under _ (.conjRight both)) hit))

def save (old : Proof Δ (pages k labels p)) (cur : Proof Δ (board k labels b)) :
    Proof Δ (pages k labels (savedPage p b)) := by
  have e := (extendEq (Source.cell b .zero) p (Δ := Δ)).symmEq
  exact (mapTwo (Inputs.check (Entries.step (pageTest k))) (mapOne Lists.size e)
    (mapTwo .pairCode e (.refl labels))).eqTrans (Entries.append old ((verify _ _ _).give cur))

def debitState (old : Proof Δ (state k labels p b)) : Proof Δ (state k labels p (debit b)) := by
  have rest := Proof.conjRight old
  have both := Proof.conjRight (Proof.conjRight rest)
  exact .conjIntro (Prefix.Check.debitState (.conjLeft old)) (.conjIntro (.conjLeft rest)
    (.conjIntro (.conjLeft (.conjRight rest)) (.conjIntro (charge (.conjLeft both)) (.conjRight both))))

def appendState (old : Proof Δ (state k labels p b))
    (fresh : ∀ {A B C : Formula n} {j : Term n}, Proof (C :: B :: A :: Δ) (.eq l (Ledger.row j)) →
      Proof (C :: B :: A :: Δ) (valid k (Travel.snoc labels l) (Preserve.current k N p b c i f e)
        (width k b) j)) :
    Proof Δ (state k (Travel.snoc labels l) (savedPage p b) (afterBirth k N p b c (tag i f e))) := by
  have rest := Proof.conjRight old
  have len := Proof.conjLeft (Proof.conjRight rest)
  have both := grow (fun h => Travel.Birth.keep l h) old
  exact .conjIntro (Identity.append _ _ _ _ _ (.conjLeft old))
    (.conjIntro (replaceBound (Target.appendSize _ _).symmEq (.refl _) (withinNext (.conjLeft rest)))
    (.conjIntro ((Travel.Birth.length _ _).eqTrans ((mapOne .succ len).eqTrans (Target.appendSize _ _).symmEq))
    (.conjIntro (append len (.conjLeft both) fresh) (save (.conjRight both) (.conjLeft both)))))

end RowAnchor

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
