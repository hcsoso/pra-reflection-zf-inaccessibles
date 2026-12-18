import TimeTravelZF.BoundaryTableNestedLinkedBookCollectLeastOpcode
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
namespace Least
namespace Drawing
namespace Signal
open Reindex

def requestCode (t : Aux.Num) : Program 3 :=
  Test.term (Batch.Mixed.requestRoofs (Truth.value (fst (snd (snd (snd (.var 1))))) t))

def requestEq (t : Aux.Num) (i v g pc x w ctx xs cs log shelf : Term n) :
    let q := Decode.branch pc x w ctx xs cs log shelf
    Proof Δ (.eq (.ternary (requestCode t) i (pair v q) g) (Batch.Mixed.requestRoofs (Truth.value w t))) := by
  let q := Decode.branch pc x w ctx xs cs log shelf
  let σ := Generate.triple i (pair v q) g
  have eq := Test.termEq (Δ := Δ) σ
    (Batch.Mixed.requestRoofs (Truth.value (fst (snd (snd (snd (.var 1))))) t))
  simp only [Batch.Mixed.requestRoofs,Truth.value,val,pair,fst,snd,Term.subst_binary,
    Term.subst_unary,Term.subst_one,Term.subst_zero,Term.subst] at eq
  have env := leftField (rightField (rightField (rightField (Proof.refl (Δ := Δ) (pair v q)))))
  exact eq.eqTrans (mapTwo .pairCode (.refl _) (mapTwo _ env (.refl _)))

def resume (k : Nat) (A : Aux.F) (t : Aux.Num) (g reg w ctx xs cs log shelf origin : Term n) :=
  let src := Generate.decode reg
  command k A t (header g).budget src.log src.board log shelf w ctx xs cs origin

def layout (k : Nat) (A : Aux.F) (t : Aux.Num) : Term 9 :=
  resume k A t (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8)

def values (g reg w ctx xs cs log shelf origin : Term n) : Fin 9 → Term n :=
  Fin.cases g (Fin.cases reg (Fin.cases w (Fin.cases ctx (Fin.cases xs (Fin.cases cs
    (Fin.cases log (Fin.cases shelf (Fin.cases origin Fin.elim0))))))))

set_option maxHeartbeats 1800000 in
theorem inst (k : Nat) (A : Aux.F) (t : Aux.Num) (g reg w ctx xs cs log shelf origin : Term n) :
    (layout k A t).subst (values g reg w ctx xs cs log shelf origin) =
      resume k A t g reg w ctx xs cs log shelf origin := by
  simp only [layout,resume,command,Truth.value,Output.substRequest,targetFormula,formulas,
    dataAt,seed,Initial.Journal.pack,Initial.Iterate.pack,Initial.rootTrees,pick,
    Initial.Journal.substRun,Initial.Journal.bookAt,Initial.Journal.tokens,Initial.Journal.proofsAt,
    Initial.Iterate.values,Initial.Iterate.trees,Initial.treesAt,two,Minimum.goal,Minimum.offerTree,
    Minimum.argument,Minimum.frame,Minimum.question,Minimum.liftedGoal,rebuilt,Regular.Refill.repack,
    Output.substRebuild,val,joinCode,evidencePair,note,noteAt,refAt,images,Cert.pointer,Cert.details,
    Env.get,Shelf.saved,levelAt,Shelf.first,Shelf.second,amountAt,historyA,historyB,Nested.record,packet,
    Join.aligned,Inputs.pick,Exit.pos,ProofTree.Context.owner,Path.Retain.rebuild,Path.run,Path.runAt,
    Path.pack,Path.addr,Path.radius,Path.limit,plus,Env.extended,hd,
    TreeScan.node,Cert.header,Exit.neg,TreeScan.push,tagTerm,header,Generate.decode,debit,chargedBody,
    Target.body,Target.pair,parts,companions,charge,Command.pointer,controls,pair,fst,snd,
    Term.subst_one,Term.subst_zero,Term.numeral,Term.subst_binary,Term.subst_unary,
    Term.subst,values,Fin.cases_zero]
  all_goals rfl

def selectors : Arguments 3 9 :=
  let L := fun x : Program 3 => leftCode.apply₁ x
  let R := fun x : Program 3 => rightCode.apply₁ x
  let frame := R (R queuePart)
  let rows := R frame
  let tail := R rows
  .cons (.proj 2) (.cons (R (.proj 0)) (.cons (L frame) (.cons (L (L rows)) (.cons (R (L rows))
    (.cons (L tail) (.cons (L (R tail)) (.cons (R (R tail)) (.cons queuePart .nil))))))))

def program (k : Nat) (A : Aux.F) (t : Aux.Num) : Program 3 := .comp (Test.term (layout k A t)) selectors

def read (k : Nat) (A : Aux.F) (t : Aux.Num) (i v g reg pc x w ctx xs cs log shelf : Term n) :
    let q := Decode.branch pc x w ctx xs cs log shelf
    Proof Δ (.eq (.ternary (program k A t) (pair i reg) (pair v q) g)
      (resume k A t g reg w ctx xs cs log shelf q)) := by
  let q := Decode.branch pc x w ctx xs cs log shelf
  let σ := Generate.triple (pair i reg) (pair v q) g
  have e := Test.termEq (Δ := Δ) (values g reg w ctx xs cs log shelf q) (layout k A t)
  rw [inst] at e
  refine Proof.eqTrans ?_ e
  refine Proof.replaceArgs (f := Test.term (layout k A t)) (xs := argumentTerms σ selectors)
    (.equation (.comp _ selectors σ)) ?_
  have entry := queueEq (Δ := Δ) (pair i reg) g (Proof.refl (pair v q))
  have base := (unaryComp .rightCode _ σ entry).eqTrans (pairFields.right _ _)
  have frame := (unaryComp .rightCode _ σ base).eqTrans (pairFields.right _ _)
  have rows := (unaryComp .rightCode _ σ frame).eqTrans (pairFields.right _ _)
  have inputs := (unaryComp .leftCode _ σ rows).eqTrans (pairFields.left _ _)
  have tail := (unaryComp .rightCode _ σ rows).eqTrans (pairFields.right _ _)
  have book := (unaryComp .rightCode _ σ tail).eqTrans (pairFields.right _ _)
  exact consEq (.equation (.proj 2 σ))
    (consEq ((unaryComp .rightCode (.proj 0) σ (.equation (.proj 0 σ))).eqTrans (pairFields.right _ _))
    (consEq ((unaryComp .leftCode _ σ frame).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ σ inputs).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ σ inputs).eqTrans (pairFields.right _ _))
    (consEq ((unaryComp .leftCode _ σ tail).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ σ book).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ σ book).eqTrans (pairFields.right _ _))
    (consEq entry (fun j => Fin.elim0 j)))))))))

end Signal
end Drawing
end Least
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
