import TimeTravelZF.BoundaryTableNestedLinkedBookCollectServiceMode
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
open Transfer.Dest (minimum regular)

def selector : Program 3 := Test.term (mode (note (selectedKey (.var 0) (.var 1) (.var 2))))

def selectorEq (ctx cs f : Term n) :
    Proof Δ (.eq (.ternary selector ctx cs f) (mode (note (selectedKey ctx cs f)))) := by
  let σ := Generate.triple ctx cs f
  have e := Test.termEq (Δ := Δ) σ (mode (note (selectedKey (.var 0) (.var 1) (.var 2))))
  simp only [mode,Support.Check.which,selectedKey,note,noteAt,Cert.pointer,Cert.details,
    Inputs.pick,Exit.pos,Env.get,Exit.neg,TreeScan.push,Annotation.frame,hd,Term.numeral,Term.subst_zero,fst,snd,
    Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst] at e
  exact e

def request (v ctx cs f log shelf origin : Term n) :=
  tagged 9 (pair v (pair (Control.callState ctx cs f log shelf) origin))

def modeCode : Program 1 :=
  let L := fun p : Program 1 => Program.leftCode.apply₁ p
  let R := fun p : Program 1 => Program.rightCode.apply₁ p
  let body := R (L (R (R (.proj 0))))
  let args := L (R body)
  selector.apply₃ (L args) (R args) (L body)

def modeEq (v ctx cs f log shelf origin : Term n) :
    Proof Δ (.eq (.unary modeCode (request v ctx cs f log shelf origin)) (mode (note (selectedKey ctx cs f)))) := by
  let q := request v ctx cs f log shelf origin
  let σ : Fin 1 → Term n := Fin.cases q Fin.elim0
  have id : Proof Δ (.eq (.app (.proj 0) σ) q) := .equation (.proj 0 σ)
  have code := (unaryComp .rightCode _ σ id).eqTrans (pairFields.right _ _)
  have data := (unaryComp .rightCode _ σ code).eqTrans (pairFields.right _ _)
  have call := (unaryComp .leftCode _ σ data).eqTrans (pairFields.left _ _)
  have body := (unaryComp .rightCode _ σ call).eqTrans (pairFields.right _ _)
  have key := (unaryComp .leftCode _ σ body).eqTrans (pairFields.left _ _)
  have kids := (unaryComp .rightCode _ σ body).eqTrans (pairFields.right _ _)
  have args := (unaryComp .leftCode _ σ kids).eqTrans (pairFields.left _ _)
  have left := (unaryComp .leftCode _ σ args).eqTrans (pairFields.left _ _)
  have right := (unaryComp .rightCode _ σ args).eqTrans (pairFields.right _ _)
  exact (ternaryComp selector _ _ _ σ left right key).eqTrans (selectorEq _ _ _)

def choice (N s labels t r m : Term n) :=
  Formula.imp (Formula.conj (.eq m .one) (regular t r)).neg
    (.imp (Formula.conj (.eq m (.numeral 2)) (minimum t r Minimum.Gate.catalog)).neg
    (.imp (Formula.conj (.eq m (.numeral 3)) (Safe.insertion false N s labels t r)).neg
    (.imp (Formula.conj (.eq m (.numeral 4)) (Safe.insertion true N s labels t r)).neg
      (.conj (.eq m (.numeral 5)) (Safe.collection N s t r)))))

def choose (eq : Proof Δ (.eq m (mode t))) (route : Proof Δ (Safe.routes N s labels t r)) :
    Proof Δ (choice N s labels t r m) := by
  refine dispatch route ?_ ?_ ?_ ?_ ?_
  · intro tag
    have h : Proof (regular t r :: Δ) (regular t r) := .logical (.premise .zero)
    have pair := Proof.conjIntro ((PRA.under _ eq).eqTrans tag) h
    exact (.impIntro (.absurd (.impElim (.logical (.premise .zero)) (PRA.under _ pair))))
  · intro tag
    have h : Proof (minimum t r Minimum.Gate.catalog :: Δ) (minimum t r Minimum.Gate.catalog) := .logical (.premise .zero)
    have pair := Proof.conjIntro ((PRA.under _ eq).eqTrans tag) h
    exact (.impIntro (.impIntro (.absurd (.impElim (.logical (.premise .zero)) (PRA.under _ (PRA.under _ pair))))))
  · intro tag
    have h : Proof (Safe.insertion false N s labels t r :: Δ) (Safe.insertion false N s labels t r) := .logical (.premise .zero)
    have pair := Proof.conjIntro ((PRA.under _ eq).eqTrans tag) h
    exact (.impIntro (.impIntro (.impIntro (.absurd (.impElim (.logical (.premise .zero)) (PRA.under _ (PRA.under _ (PRA.under _ pair))))))))
  · intro tag
    have h : Proof (Safe.insertion true N s labels t r :: Δ) (Safe.insertion true N s labels t r) := .logical (.premise .zero)
    have pair := Proof.conjIntro ((PRA.under _ eq).eqTrans tag) h
    exact (.impIntro (.impIntro (.impIntro (.impIntro (.absurd (.impElim (.logical (.premise .zero)) (PRA.under _ (PRA.under _ (PRA.under _ (PRA.under _ pair))))))))))
  · intro tag
    have h : Proof (Safe.collection N s t r :: Δ) (Safe.collection N s t r) := .logical (.premise .zero)
    have pair := Proof.conjIntro ((PRA.under _ eq).eqTrans tag) h
    exact (.impIntro (.impIntro (.impIntro (.impIntro (PRA.under _ (PRA.under _ (PRA.under _ (PRA.under _ pair))))))))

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
