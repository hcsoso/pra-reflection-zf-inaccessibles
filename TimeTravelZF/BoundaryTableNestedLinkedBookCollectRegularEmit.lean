import TimeTravelZF.BoundaryTableNestedLinkedBookCollectRegularDescent
import TimeTravelZF.BoundaryTableNestedLinkedBookCollectMixedRefill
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

namespace Active
open ObjectWalk ObjectWalk.Joint
open Travel.Agreement.Occurrence
open Nested.Right (moved projections renew)


namespace Edges
open Travel.Birth (boundedEdge)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control
  (projectEdge unpackEdge birthEdge chargeEdge)
open Ledger.Facts (pt)

namespace Source

namespace Selected
open Separate
open Support.Check.Origin (leftHole rightHole)

namespace Tail
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (leftGeometry riseReturned syncSaved)

namespace Book
open Store (ctxOf xsOf pageOf)

namespace Collection

namespace Service
namespace Regular
open Shelf (liveTree)
variable {args certs origin : Term n}

def candidate (k : Nat) (g args certs f : Term n) :=
  lhs (ProofTree.Move.proofAt (liveTree k (header g).budget args certs f))

/-- Project the returned value from the same reconstructed call used for
ordinary resumption. This is the witness in the positive overlap proof. -/
def witness (q : Term n) := lhs (hd (snd (fst (snd (snd (snd q))))))

def witnessCode : Program 1 := Test.term (witness (.var 0))

def witnessEq (q : Term n) : Proof Δ (.eq (.unary witnessCode q) (witness q)) := by
  have e := Test.termEq (Δ := Δ) (Fin.cases q (fun j => Fin.elim0 j) : Fin 1 → Term n) (witness (.var 0))
  simp only [witness,lhs,tl,hd,snd,fst,Term.subst_unary,Term.subst] at e
  exact e

def project (k : Nat) (g args certs f log shelf : Term n) :
    Proof Δ (.eq (.unary witnessCode (Control.resumeState k g args certs f log shelf))
      (candidate k g args certs f)) := by
  have e := Proof.refl (Δ := Δ) (Control.resumeState k g args certs f log shelf)
  have xs := rightField (leftField (rightField (rightField (rightField e))))
  have top := (mapOne .leftCode (mapOne .pred xs)).eqTrans (headEq _ _)
  exact (witnessEq _).eqTrans (mapOne .leftCode (mapOne .rightCode (mapOne .pred top)))

def receiverCode : Program 3 :=
  let R := fun p : Program 3 => Program.rightCode.apply₁ p
  Program.pairCode.apply₂ regPart (Program.leftCode.apply₁ (R (R queuePart)))

def responseAt (k : Nat) : Program 3 :=
  (Control.execute true k).apply₃ (.proj 0) receiverCode (.proj 2)

def responseEq (k : Nat) (i v g u args certs f log shelf origin : Term n) :
    Proof Δ (.eq (.ternary (responseAt k) i (pair v (request u args certs f log shelf origin)) g)
      (Control.resumeState k g args certs f log shelf)) := by
  let q := request u args certs f log shelf origin
  let σ := Generate.triple i (pair v q) g
  have code := queueEq (Δ := Δ) i g (Proof.refl (pair v q))
  have cell := (unaryComp .rightCode _ σ code).eqTrans (pairFields.right _ _)
  have data := (unaryComp .rightCode _ σ cell).eqTrans (pairFields.right _ _)
  have call := (unaryComp .leftCode _ σ data).eqTrans (pairFields.left _ _)
  have state := binaryComp .pairCode regPart _ σ (regEq i g (.refl _)) call
  exact (ternaryComp (Control.execute true k) (.proj 0) receiverCode (.proj 2) σ
    (.equation (.proj 0 σ)) state (.equation (.proj 2 σ))).eqTrans (Control.executeEq true k _ _ _ _ _ _ _ _)

def resetAt (k : Nat) : Program 3 :=
  Program.pairCode.apply₂ (.zero 3) (Program.pairCode.apply₂ (.zero 3)
    (Command.resetCode.apply₂ regPart (witnessCode.apply₁ (responseAt k))))

def resetEq (k : Nat) (i v g u args certs f log shelf origin : Term n) :
    Proof Δ (.eq (.ternary (resetAt k) i (pair v (request u args certs f log shelf origin)) g)
      (Batch.Mixed.original (Command.issueReset (Generate.decode v).board (candidate k g args certs f)))) := by
  let q := request u args certs f log shelf origin
  let σ := Generate.triple i (pair v q) g
  have arg := (unaryComp witnessCode _ σ (responseEq (Δ := Δ) k i v g u args certs f log shelf origin)).eqTrans
    (project _ _ _ _ _ _ _)
  have raw := (binaryComp Command.resetCode regPart _ σ (regEq i g (.refl _)) arg).eqTrans
    (Command.resetCodeEq _ _)
  exact binaryComp .pairCode (.zero 3) _ σ (.equation (.zero σ))
    (binaryComp .pairCode (.zero 3) _ σ (.equation (.zero σ)) raw)

def chooseReset (k : Nat) (other : Program 3) :=
  Program.ifZero.apply₃ (Program.pred.apply₁ (modeCode.apply₁ queuePart)) (resetAt k) other

def selectReset (k : Nat) (other : Program 3) (i v g u log shelf origin : Term n)
    (reg : Proof Δ (Transfer.Dest.regular (note (selectedKey args certs f))
      (refAt (fst (selectedKey args certs f))))) :
    Proof Δ (.eq (.ternary (chooseReset k other) i (pair v (request u args certs f log shelf origin)) g)
      (Batch.Mixed.original (Command.issueReset (Generate.decode v).board (candidate k g args certs f)))) := by
  let q := request u args certs f log shelf origin
  let σ := Generate.triple i (pair v q) g
  have test := (unaryComp modeCode queuePart σ (queueEq (Δ := Δ) i g (.refl _))).eqTrans
    ((modeEq _ _ _ _ _ _ _).eqTrans (regularMode reg))
  have cond := (unaryComp .pred _ σ test).eqTrans (predSucc _)
  exact (ternaryComp .ifZero _ (resetAt k) other σ cond (.refl _) (.refl _)).eqTrans
    ((zeroBranch _ _).eqTrans (resetEq _ _ _ _ _ _ _ _ _ _ _))

end Regular
end Service
end Collection

end Book

end Tail

end Selected

end Source

end Edges

end Active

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
