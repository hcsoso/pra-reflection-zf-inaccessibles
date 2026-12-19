import TimeTravelZF.BoundaryTableNestedBankDrawRun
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

def uniqueStep (old : Proof Δ (unique (tape k init emit decide g i) t)) :
    Proof Δ (unique (tape k init emit decide g (.unary .succ i)) t) :=
  relocate (advanceTape (.refl _)) (selectUnique _
    (selectUnique _ (selectUnique _ old (selectUnique _ (padUnique 1 old) (padUnique 2 old)))
      (rowUnique _ old))
    (selectUnique _ (padUnique 2 (safeUnique _ old)) (blankUnique _ old)))

def only (k : Nat) (init : Program 1) (emit decide : Program 3) (a i t : Term n) :
    Proof Δ (unique (tape k init emit decide (SourceBudget.input k a) i) t) := by
  let g := SourceBudget.input k a
  let A := unique (tape k init emit decide (rise g) (.var 0)) (rise t)
  have all : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.eq _ _)) ?_ ?_
    · simp only [A,Formula.instantiate,substUnique,tape,Term.subst_binary,Term.subst,dropRise,Fin.cases_zero]
      exact relocate (initialTags k init emit decide a) (seedUnique t)
    · simp only [A,atSuccessor,substUnique,tape,Term.subst_binary,Term.subst,stepRise,Fin.cases_zero]
      exact .impIntro (uniqueStep (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,substUnique,tape,Term.subst_binary,Term.subst,dropRise,Fin.cases_zero]
    using Proof.allElim i all

def onlyInPRA (k : Nat) (init : Program 1) (emit decide : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (unique
      (tape k init emit decide (SourceBudget.input k (.var 2)) (.var 1)) (.var 0))))) :=
  .allIntro (.allIntro (.allIntro (only _ _ _ _ _ _ _)))

def target (eq : Proof Δ (.eq (tape k init emit decide (SourceBudget.input k a) i) L))
    (h : Proof Δ (Ledger.Facts.supply L (snapshot k p b) y)) : Proof Δ (marked k b y) :=
  Span.identify h (.impElim (relocate eq.symmEq (only _ _ _ _ _ _ _)) (.conjRight (.conjRight h)))


namespace Span

def authorized (k : Nat) (init : Program 1) (emit decide : Program 3) (a i L y j : Term n) :=
  let pol := strategy k init emit decide
  let g := SourceBudget.input k a
  let src := Batch.Mixed.now k pol g i
  Formula.imp (Inputs.passes (Batch.Mixed.check k pol) i g)
    (.imp (.eq (tape k init emit decide g i) L)
    (.imp (.eq (size L) (size src.log))
    (.imp (Ledger.Facts.supply L (snapshot k src.log src.board) y)
    (.imp (nonzeroTerm (Frame.fuel src.board))
    (.imp (.eq (Batch.Mixed.action k pol g i) (Batch.Mixed.numeralRow (below (below y)) j))
      (completed k init emit decide a i L y j))))))

def rowInPRA (k : Nat) (init : Program 1) (emit decide : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all
      (authorized k init emit decide (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))) := by
  repeat apply Proof.allIntro
  unfold authorized
  repeat apply Proof.impIntro
  exact execute
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (target (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
      (.logical (.premise (.succ (.succ .zero)))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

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
