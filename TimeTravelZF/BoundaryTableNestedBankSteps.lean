import TimeTravelZF.BoundaryTableNestedBankBatches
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

def atBoard (k : Nat) (src : Row n) := present k src.board

def matched (eq : Proof Δ (matchesRow dst src)) (old : Proof Δ (atBoard k src)) :
    Proof Δ (atBoard k dst) :=
  change (.conjLeft (.conjRight eq)) old

def controlsChange (t : Term n) (ok : Proof Δ (present k (Target.body d g m s))) :
    Proof Δ (present k (Target.body d g m t)) :=
  dotsChange ((pairFields.left _ _).eqTrans (pairFields.left _ _).symmEq) ok

def drawStep (old : Proof Δ (atBoard k src))
    (ok : Proof Δ (drawing k cfg src dst d g m r s a i f x)) :
    Proof Δ (atBoard k dst) :=
  matched (.conjRight (.conjRight ok)) (birth _ _ _ _ _ _
    (controlsChange (pair r s) (change (Proof.conjLeft ok).symmEq old)))

def pairStep (old : Proof Δ (atBoard k src))
    (ok : Proof Δ (pairing k cfg src dst d g m r s a)) :
    Proof Δ (atBoard k dst) :=
  matched (.conjRight (.conjRight ok)) (series cfg.budget src.log a 2
    (controlsChange (pair r s) (change (Proof.conjLeft ok).symmEq old)))

def anyDraw (old : Proof Δ (atBoard k src)) (ok : Proof Δ (eitherDraw k cfg src dst d g m r s a i f x)) :
    Proof Δ (atBoard k dst) :=
  casesOf ok (drawStep (PRA.under _ old) (.logical (.premise .zero))) (pairStep (PRA.under _ old) (.logical (.premise .zero)))

def resetStep (old : Proof Δ (atBoard k src))
    (ok : Proof Δ (descending k cfg src dst d g m s x)) :
    Proof Δ (atBoard k dst) := by
  have pre := change (Proof.conjLeft ok).symmEq old
  exact matched (.conjRight (.conjRight ok)) (controlsChange (pair cfg.budget (.unary .succ x)) pre)

def returnStep (old : Proof Δ (atBoard k src))
    (ok : Proof Δ (returning k cfg src dst x y s r a d v g w)) :
    Proof Δ (atBoard k dst) := by
  have h1 := Proof.conjRight ok
  have h2 := Proof.conjRight h1
  have h3 := Proof.conjRight h2
  have h4 := Proof.conjRight h3
  have h5 := Proof.conjRight h4
  have h6 := Proof.conjRight h5
  have h7 := Proof.conjRight h6
  have h8 := Proof.conjRight h7
  have h9 := Proof.conjRight h8
  have h10 := Proof.conjRight h9
  have h11 := Proof.conjRight h10
  exact matched (.conjRight h11)
    (trip v (Travel.fields a d g r y) old)

def other (old : Proof Δ (atBoard k src))
    (ok : Proof Δ (.imp (descending k cfg src dst d g m c j).neg
      (returning k cfg src dst x y s r a A v B w))) :
    Proof Δ (atBoard k dst) :=
  casesOf ok (resetStep (PRA.under _ old) (.logical (.premise .zero)))
    (returnStep (PRA.under _ old) (.logical (.premise .zero)))

def standard (old : Proof Δ (atBoard k src)) (ok : Proof Δ (History.transition k cfg src dst t)) :
    Proof Δ (atBoard k dst) :=
  casesOf ok (anyDraw (PRA.under _ old) (.logical (.premise .zero)))
    (other (PRA.under _ old) (.logical (.premise .zero)))



def numeral (ok : Proof Δ (Batch.allowed k src x))
    (out : Proof Δ (.eq R (encode (Batch.write k cfg src x i)))) (old : Proof Δ (atBoard k src)) :
    Proof Δ (atBoard k (decode R)) :=
  matched (src := Batch.write k cfg src x i) (decodeEq out)
    (.impElim (rowAll _ _ _ _ _ _) (.conjIntro (Batch.chargedLive (.conjRight ok)) (charge old)))

def batchStep (out : Proof Δ (.eq R (Batch.update k a v z)))
    (ok : Proof Δ (Batch.guard k a v z)) (old : Proof Δ (atBoard k (decode v))) :
    Proof Δ (atBoard k (decode R)) := by
  let A := Formula.eq (fst z) .zero
  let B := nonzeroTerm (fst z)
  refine Orient.split A ?_ ?_
  · have choice : Proof (A :: Δ) A := assumeEq
    have eq := (PRA.under A out).eqTrans ((mapThree .ifZero choice (.refl _) (.refl _)).eqTrans
      ((zeroBranch _ _).eqTrans (Generate.updateEq _ _ _ _)))
    exact standard (PRA.under A old) (generatedStep eq (.impElim (.conjLeft (PRA.under A ok)) choice))
  · have choice : Proof (B :: Δ) B := .logical (.premise .zero)
    have eq := (PRA.under B out).eqTrans ((mapThree .ifZero
      (.impElim (zeroCases _) choice) (.refl _) (.refl _)).eqTrans (succBranch _ _ _))
    exact numeral (.impElim (.conjRight (PRA.under B ok)) choice) eq (PRA.under B old)

def advanceWord (out : Proof Δ (.eq R (Batch.Mixed.update k a v z)))
    (ok : Proof Δ (Batch.Mixed.guard k a v z)) (old : Proof Δ (atBoard k (decode v))) :
    Proof Δ (atBoard k (decode R)) := by
  let A := Formula.eq (fst z) .zero
  let B := nonzeroTerm (fst z)
  refine Orient.split A ?_ ?_
  · have choice : Proof (A :: Δ) A := assumeEq
    have eq := (PRA.under A out).eqTrans ((mapThree .ifZero choice (.refl _) (.refl _)).eqTrans
      ((zeroBranch _ _).eqTrans (Batch.machineEq _ _ _ _)))
    exact batchStep eq (.impElim (.conjLeft (PRA.under A ok)) choice) (PRA.under A old)
  · have choice : Proof (B :: Δ) B := .logical (.premise .zero)
    exact Batch.Mixed.splitPaid (PRA.under B out) (PRA.under B ok) choice
      (fun _ eq => matched (src := Insertion.issue k (Generate.config a) (decode v) (snd z))
        (decodeEq eq) (issued _ _ (PRA.under _ (PRA.under B old))))
      (fun _ eq => matched (src := Batch.Roofs.write k (Generate.config a) (decode v) (.unary .succ (snd z)))
        (decodeEq eq) (.impElim (roofAll _ _ _ _ _) (charge (PRA.under _ (PRA.under B old)))))

def atTime (k : Nat) (policy : Program 3) (g i : Term n) :=
  atBoard k (Batch.Mixed.now k policy g i)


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
