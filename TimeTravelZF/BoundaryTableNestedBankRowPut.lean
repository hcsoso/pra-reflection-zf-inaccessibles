import TimeTravelZF.BoundaryTableNestedBankRowArchive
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
open Ledger.Seal

def changeLabels (e : Proof Δ (.eq L labels)) (old : Proof Δ (state k labels p b)) :
    Proof Δ (state k L p b) := by
  let A := state k (.var 0) (rise p) (rise b)
  have inst (z : Term n) : A.instantiate z = state k z p b := by
    simp only [A,Formula.instantiate,substState,dropRise,Term.subst,Fin.cases_zero]
  rw [← inst]
  apply Proof.replace A e.symmEq
  rw [inst]
  exact old

def changePages (e : Proof Δ (.eq P p)) (old : Proof Δ (state k labels p b)) :
    Proof Δ (state k labels P b) := by
  let A := state k (rise labels) (.var 0) (rise b)
  have inst (z : Term n) : A.instantiate z = state k labels z b := by
    simp only [A,Formula.instantiate,substState,dropRise,Term.subst,Fin.cases_zero]
  rw [← inst]
  apply Proof.replace A e.symmEq
  rw [inst]
  exact old

def changeBoard (e : Proof Δ (.eq B b)) (old : Proof Δ (state k labels p b)) :
    Proof Δ (state k labels p B) := by
  let A := state k (rise labels) (rise p) (.var 0)
  have inst (z : Term n) : A.instantiate z = state k labels p z := by
    simp only [A,Formula.instantiate,substState,dropRise,Term.subst,Fin.cases_zero]
  rw [← inst]
  apply Proof.replace A e.symmEq
  rw [inst]
  exact old

def replace (lab : Proof Δ (.eq L labels)) (pe : Proof Δ (.eq P p)) (be : Proof Δ (.eq B b))
    (old : Proof Δ (state k labels p b)) : Proof Δ (state k L P B) :=
  changeLabels lab (changePages pe (changeBoard be old))

def reindex (lab : Proof Δ (.eq L labels)) (eq : Proof Δ (.eq t s))
    (old : Proof Δ (valid k labels s y j)) : Proof Δ (valid k L t y j) := by
  have both := Proof.conjRight (Proof.conjRight old)
  exact .conjIntro (.conjLeft old) (.conjIntro (.conjLeft (.conjRight old))
    (.conjIntro ((mapTwo (Inputs.check Ledger.Block.test) (.refl _)
      (mapTwo .pairCode lab (mapTwo .pairCode eq (.refl _)))).eqTrans (.conjLeft both))
      ((mapTwo (Inputs.check Steps.test) (.refl _) (mapTwo .pairCode eq (.refl _))).eqTrans (.conjRight both))))

def newSnap (k : Nat) (ar : Term n) (eq : Proof Δ (.eq B b)) :
    Proof Δ (.eq (Prefix.Check.paged ar k B) (Prefix.Check.paged ar k b)) := by
  have rest := mapOne .rightCode eq
  exact mapTwo .pairCode (.refl _)
    (mapTwo .pairCode (mapTwo (Lists.transform (Prefix.Check.reader k))
      (mapOne Lists.indices (mapOne (Machine.width k) eq)) eq)
      (mapTwo .pairCode (mapOne .leftCode rest) (mapOne .rightCode (mapOne .rightCode rest))))

def step (src : Proof Δ (state k L P B)) (hx : Proof Δ (inBoard k b x))
    (al : Proof Δ (BankSeed.aligned labels p))
    (eq : Proof Δ (.eq (Numerals.point k b j) (width k B)))
    (lab : Proof Δ (.eq (Prefix.tags labels j) (savedPage L (Numerals.label j))))
    (pe : Proof Δ (.eq (pagesAt k M p b x j) (savedPage P B)))
    (be : Proof Δ (.eq (boardAt k M p b x j) (Numerals.put k M P B c y))) :
    Proof Δ (state k (Prefix.tags labels j) (pagesAt k M p b x j) (boardAt k M p b x j)) := by
  let ar := Supply.archive k (savedPage P B)
  have low : Proof Δ (Internal.lower (width k b) (.numeral k)) := fitOfGap (Permanent.widthEq k b).symmEq
  have top := replacePoint eq (birth ar M j hx low al)
  have stored := lab.eqTrans (extendEq _ _).symmEq
  have fresh := reindex stored.symmEq (newSnap k ar be.symmEq) top
  refine replace stored pe be (appendState src ?_)
  intro A₁ A₂ A₃ j₀ same
  have e : Proof (A₃ :: A₂ :: A₁ :: Δ) (.eq j j₀) := (Script.Scan.tailEq _ _).symmEq.eqTrans
    ((Ledger.tailEqOf same).eqTrans (Script.Scan.tailEq _ _))
  exact changeHeight e (PRA.under A₃ (PRA.under A₂ (PRA.under A₁ fresh)))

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
