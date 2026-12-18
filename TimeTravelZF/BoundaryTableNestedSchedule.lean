import TimeTravelZF.BoundaryTableNestedBinderCode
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

def narrow (pc x w ctx xs cs log shelf : Term n) :=
  let h := TreeScan.argument x
  branch pc (lhs x) w h (Reindex.subset ctx h xs) (Reindex.subset ctx h cs) log shelf

def splitRows (ctx d xs : Term n) :=
  let a := Inputs.pick ctx xs (tagTerm 9 d)
  TreeScan.push (lhs a) (TreeScan.push (rhs a) xs)

def unpackBranch (pc x w ctx xs cs log shelf : Term n) :=
  let d := TreeScan.argument x
  branch pc (lhs x) w (TreeScan.push (fst d) (TreeScan.push (snd d) ctx))
    (splitRows ctx d xs) (splitRows ctx d cs) log shelf

/-- Test complete source cells and leave unrecognized branches to the next handler. -/
def choose (pc x w ctx xs cs log shelf : Term n) :=
  let f := TreeScan.argument x
  Path.pick (Commute.delta x (cutCell f ctx (lhs x) (rhs x)))
    (requestAt x pc log w xs ctx .zero .zero cs shelf)
    (Path.pick (Commute.delta x (clashCell f ctx))
      (Path.pick (Annotation.left (note (selectedKey ctx cs f)))
        (waiting (Control.callState ctx cs f log shelf) (branch pc x w ctx xs cs log shelf)) (Control.callState ctx cs f log shelf))
      (Path.pick (Commute.delta x (unaryCell 1 f ctx (lhs x)))
        (tagged 7 (narrow pc x w ctx xs cs log shelf))
        (Path.pick (Commute.delta x (unaryCell 3 f ctx (lhs x)))
          (tagged 7 (unpackBranch pc x w ctx xs cs log shelf))
          (Path.pick (Commute.delta x (TreeScan.terminal (fst f) (snd f) ctx))
            (Join.requestFor pc x w ctx xs cs log shelf (fst f) (snd f))
            (Path.pick (Commute.delta x (unaryCell 6 f ctx (lhs x)))
              (tagged 7 (Thin.Raise.next pc x w ctx xs cs log shelf))
              (Path.pick (Commute.delta x (unaryCell 7 f ctx (lhs x)))
                (Thin.Instance.requestFor pc x w ctx xs cs log shelf)
                (branch pc x w ctx xs cs log shelf)))))))

def layout : Term 8 :=
  choose (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7)

def params (pc x w ctx xs cs log shelf : Term n) : Fin 8 → Term n :=
  (Fin.cases pc (Fin.cases x (Fin.cases w (Fin.cases ctx (Fin.cases xs (Fin.cases cs (Fin.cases log (Fin.cases shelf Fin.elim0))))))))

set_option maxHeartbeats 1200000 in
theorem instantiate (pc x w ctx xs cs log shelf : Term n) :
    layout.subst (params pc x w ctx xs cs log shelf) = choose pc x w ctx xs cs log shelf := by
  simp only [layout,params,choose,waiting,Path.pick,Commute.delta,TreeScan.argument,TreeScan.instr,
    TreeScan.fields,Thin.Raise.next,Thin.Raise.witness,Thin.Raise.tailTrees,Depth.Ledger.DynamicRows.cells,
    Travel.mapped,Grid.indices,size,Path.Retain.Rows.arg,Env.extended,imageOf,
    Thin.Instance.requestFor,Thin.Instance.keyAt,Thin.Instance.context,Thin.Instance.trees,
    Thin.Instance.cert,Thin.Instance.value,Exit.premise,Path.Retain.restoreTree,
    TreeScan.terminal,deniedCtx,Join.requestFor,Join.joinKey,Join.context,Join.trees,
    Join.cert,Join.value,Join.aligned,Path.Retain.rebuild,Path.run,Path.runAt,Path.addr,Path.radius,
    Travel.plus,Path.limit,Path.pack,owner,Cert.header,TreeScan.node,evidencePair,targetJoin,joinCode,unaryCell,narrow,unpackBranch,splitRows,Reindex.subset,cutCell,clashCell,Stock.cellTerm,tagTerm,requestAt,payload,tagged,
    Control.callState,Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct.Feedback.control,
    Annotation.left,note,noteAt,selectedKey,Cert.pointer,Cert.details,Inputs.pick,Exit.pos,Env.get,Exit.neg,TreeScan.push,
    branch,lhs,rhs,hd,tl,fst,snd,pair,Term.numeral,Term.subst_ternary,Term.subst_binary,
    Term.subst_unary,Term.subst_one,Term.subst_zero,Term.subst]
  all_goals rfl

def inputs : Arguments 1 8 :=
  let L := fun x : Program 1 => leftCode.apply₁ x
  let R := fun x : Program 1 => rightCode.apply₁ x
  (.cons (L (L (R (.proj 0))))
    (.cons (R (L (R (.proj 0))))
    (.cons (L (R (R (.proj 0))))
    (.cons (L (L (R (R (R (.proj 0))))))
    (.cons (R (L (R (R (R (.proj 0))))))
    (.cons (L (R (R (R (R (.proj 0))))))
    (.cons (L (R (R (R (R (R (.proj 0)))))))
    (.cons (R (R (R (R (R (R (.proj 0)))))))
    .nil))))))))

def selectCode : Program 1 := .comp (Test.term layout) inputs

def selectEq (pc x w ctx xs cs log shelf : Term n) :
    Proof Δ (.eq (.unary selectCode (branch pc x w ctx xs cs log shelf))
      (choose pc x w ctx xs cs log shelf)) := by
  let q := branch pc x w ctx xs cs log shelf
  let σ : Fin 1 → Term n := Fin.cases q Fin.elim0
  have input : Proof Δ (.eq (.app (.proj 0) σ) q) := .equation (.proj 0 σ)
  have data := (unaryComp .rightCode _ σ input).eqTrans (pairFields.right _ _)
  have h0 := (unaryComp .leftCode _ σ data).eqTrans (pairFields.left _ _)
  have h1 := (unaryComp .leftCode _ σ h0).eqTrans (pairFields.left _ _)
  have h2 := (unaryComp .rightCode _ σ h0).eqTrans (pairFields.right _ _)
  have h3 := (unaryComp .rightCode _ σ data).eqTrans (pairFields.right _ _)
  have h4 := (unaryComp .leftCode _ σ h3).eqTrans (pairFields.left _ _)
  have h5 := (unaryComp .rightCode _ σ h3).eqTrans (pairFields.right _ _)
  have h6 := (unaryComp .leftCode _ σ h5).eqTrans (pairFields.left _ _)
  have h7 := (unaryComp .leftCode _ σ h6).eqTrans (pairFields.left _ _)
  have h8 := (unaryComp .rightCode _ σ h6).eqTrans (pairFields.right _ _)
  have h9 := (unaryComp .rightCode _ σ h5).eqTrans (pairFields.right _ _)
  have h10 := (unaryComp .leftCode _ σ h9).eqTrans (pairFields.left _ _)
  have h11 := (unaryComp .rightCode _ σ h9).eqTrans (pairFields.right _ _)
  have h12 := (unaryComp .leftCode _ σ h11).eqTrans (pairFields.left _ _)
  have h13 := (unaryComp .rightCode _ σ h11).eqTrans (pairFields.right _ _)
  let vals := params pc x w ctx xs cs log shelf
  have packed : Proof Δ (.eq (.unary selectCode q) (.app (Test.term layout) vals)) := by
    refine Proof.replaceArgs (xs := argumentTerms σ inputs) (.equation (.comp _ inputs σ)) ?_
    exact (consEq h1
      (consEq h2
      (consEq h4
      (consEq h7
      (consEq h8
      (consEq h10
      (consEq h12
      (consEq h13
      (fun j => Fin.elim0 j)))))))))
  have e := Test.termEq (Δ := Δ) vals layout
  unfold vals at e
  rw [instantiate] at e
  exact packed.eqTrans e

def cutCommand (pc w xs cs log shelf : Term n)
    (enabled : Proof Δ (TreeScan.enabled cutRule scanner x ctx)) :
    Proof Δ (.eq (.unary selectCode (branch pc x w ctx xs cs log shelf))
      (requestAt x pc log w xs ctx .zero .zero cs shelf)) := by
  have eq := Proof.conjLeft (cutElim (rule := scanner) (x := x) (g := ctx)
    (.conjLeft enabled) (.conjRight enabled))
  exact (selectEq _ _ _ _ _ _ _ _).eqTrans (Path.yes eq _ _)

def kind (s u ctx l r : Term n) :
    Proof Δ (.eq (fst (hd (Stock.cellTerm s u ctx l r))) s) :=
  (mapOne .leftCode (headEq _ _)).eqTrans (pairFields.left _ _)

def clashCase (pc w xs cs log shelf : Term n)
    (enabled : Proof Δ (TreeScan.enabled clashRule scanner x ctx)) :
    Proof Δ (.eq (.unary selectCode (branch pc x w ctx xs cs log shelf))
      (Path.pick (Annotation.left (note (selectedKey ctx cs (TreeScan.argument x))))
        (waiting (Control.callState ctx cs (TreeScan.argument x) log shelf) (branch pc x w ctx xs cs log shelf)) (Control.callState ctx cs (TreeScan.argument x) log shelf))) := by
  have eq := Proof.conjLeft (clashElim enabled)
  let f := TreeScan.argument x
  have miss : Proof Δ (Formula.eq x (cutCell f ctx (lhs x) (rhs x))).neg := by
    apply Proof.impIntro
    have same := (PRA.under (Formula.eq x (cutCell f ctx (lhs x) (rhs x))) eq).symmEq.eqTrans
      (Proof.logical (.premise .zero))
    have tags := mapOne .leftCode (mapOne .leftCode (mapOne .pred same))
    exact .impElim (Anchor.distinct 0 3 (by decide))
      ((kind _ _ _ _ _).symmEq.eqTrans (tags.eqTrans (kind _ _ _ _ _)))
  exact (selectEq _ _ _ _ _ _ _ _).eqTrans ((Path.no miss _ _).eqTrans (Path.yes eq _ _))

def clashCommand (pc w xs log shelf : Term n)
    (enabled : Proof Δ (TreeScan.enabled clashRule scanner x ctx))
    (nz : Proof Δ (nonzeroTerm (Annotation.left (note (selectedKey ctx cs (TreeScan.argument x)))))) :
    Proof Δ (.eq (.unary selectCode (branch pc x w ctx xs cs log shelf))
      (Control.callState ctx cs (TreeScan.argument x) log shelf)) :=
  (clashCase _ _ _ _ _ _ enabled).eqTrans
    ((mapThree .ifZero (.impElim (zeroCases _) nz) (.refl _) (.refl _)).eqTrans (succBranch _ _ _))

def serviceCommand (pc w xs log shelf : Term n)
    (enabled : Proof Δ (TreeScan.enabled clashRule scanner x ctx))
    (zero : Proof Δ (.eq (Annotation.left (note (selectedKey ctx cs (TreeScan.argument x)))) .zero)) :
    Proof Δ (.eq (.unary selectCode (branch pc x w ctx xs cs log shelf))
      (waiting (Control.callState ctx cs (TreeScan.argument x) log shelf) (branch pc x w ctx xs cs log shelf))) :=
  (clashCase _ _ _ _ _ _ enabled).eqTrans
    ((mapThree .ifZero zero (.refl _) (.refl _)).eqTrans (zeroBranch _ _))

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
