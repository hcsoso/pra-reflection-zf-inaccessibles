import TimeTravelZF.BoundaryTableNestedLinkedPrepareRun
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

namespace CollectRequest

def miss {j : Nat} (ne : 19 ≠ j) (s u v l r : Term n)
    (cell : Proof Δ (.eq x (Leaf.cell 19 (TreeScan.argument x) ctx))) :
    Proof Δ (Formula.eq x (Stock.cellTerm s (tagTerm j u) v l r)).neg := by
  let other := Stock.cellTerm s (tagTerm j u) v l r
  apply Proof.impIntro
  have eq := (PRA.under (Formula.eq x other) cell).symmEq.eqTrans (Proof.logical (.premise .zero))
  have key := mapOne .leftCode (mapOne .rightCode (mapOne .leftCode (mapOne .pred eq)))
  have tags := mapOne .leftCode (mapOne .pred key)
  exact .impElim (Anchor.distinct _ _ ne)
    ((WidthScan.tag _ _ _ _ _ _).symmEq.eqTrans (tags.eqTrans (WidthScan.tag _ _ _ _ _ _)))

def raw (pc w xs cs log shelf : Term n)
    (en : Proof Δ (TreeScan.enabled Replace.rule scanner x ctx)) :
    Proof Δ (.eq (Schedule.choose pc x w ctx xs cs log shelf)
      (Decode.branch pc x w ctx xs cs log shelf)) := by
  have cell := Proof.conjLeft (Leaf.elim (j := 19) (keys := [Lowering.fixed 8 TriggerKeys.collectKey]) en)
  refine (Path.no (miss (j := 2) (by decide) _ _ _ _ _ cell) _ _).eqTrans ?_
  refine (Path.no (miss (j := 0) (by decide) _ _ _ _ _ cell) _ _).eqTrans ?_
  refine (Path.no (miss (j := 1) (by decide) _ _ _ _ _ cell) _ _).eqTrans ?_
  refine (Path.no (miss (j := 3) (by decide) _ _ _ _ _ cell) _ _).eqTrans ?_
  refine (Path.no (miss (j := 4) (by decide) _ _ _ _ _ cell) _ _).eqTrans ?_
  refine (Path.no (miss (j := 6) (by decide) _ _ _ _ _ cell) _ _).eqTrans ?_
  exact Path.no (miss (j := 7) (by decide) _ _ _ _ _ cell) _ _

def targetAt (x : Term n) := Term.unary TriggerKeys.collectKey (pair (firstArg x) (snd (argument x)))
def keyAt (x ctx cs : Term n) := selectedKey ctx cs (targetAt x)

def packet (g reg pc x w ctx cs log shelf : Term n) :=
  let z := keyAt x ctx cs
  pair .zero (ReturnCode.carry reg (Shelf.saved z) (trip (header g).budget z)
    log pc w (snd (argument x)) (firstArg x) .zero (pair z shelf))

/-- Collection may later receive a witness at any level. At positive
height use the last permanent slot for the physical insertion. The
packet still carries the original domain in the logical frame. -/
def anchorAt (g domain : Term n) :=
  let h := (header g).height
  Term.ternary .ifZero h domain (.unary .pred h)

def assemble (g reg pc x w ctx cs log shelf : Term n) :=
  Block.beginLink (anchorAt g (pt w (firstArg x))) (keyAt x ctx cs) (packet g reg pc x w ctx cs log shelf)

def layout : Term 9 :=
  assemble (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8)

def args (g reg pc x w ctx cs log shelf : Term n) : Fin 9 → Term n :=
  Fin.cases g (Fin.cases reg (Fin.cases pc (Fin.cases x (Fin.cases w (Fin.cases ctx
    (Fin.cases cs (Fin.cases log (Fin.cases shelf Fin.elim0))))))))

set_option maxHeartbeats 1800000 in
theorem inst (g reg pc x w ctx cs log shelf : Term n) :
    layout.subst (args g reg pc x w ctx cs log shelf) = assemble g reg pc x w ctx cs log shelf := by
  simp only [layout,assemble,anchorAt,packet,Block.beginLink,Block.sendLink,askTrip,Command.ticket,Sequence.Journey.addr,tagged,
    ReturnCode.carry,header,pt,Env.obj,Env.get,
    keyAt,targetAt,firstArg,TreeScan.argument,TreeScan.instr,TreeScan.fields,
    selectedKey,Cert.pointer,Cert.details,Inputs.pick,Exit.pos,Exit.neg,TreeScan.push,
    Shelf.saved,trip,ChoiceBatch.pasteData,Merge.dot,Travel.fields,levelAt,Shelf.first,Shelf.second,
    amountAt,historyA,historyB,markDot,Grid.indices,note,noteAt,keyDot,Annotation.origin,
    hd,tl,pair,fst,snd,Term.subst_one,Term.numeral,Term.subst_zero,Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst]
  all_goals rfl

def program : Program 3 := .comp (Test.term layout) Prepare.selectors

def equation (g reg pc w xs cs log shelf : Term n)
    (en : Proof Δ (TreeScan.enabled Replace.rule scanner x ctx)) :
    Proof Δ (.eq (.ternary program g reg (Schedule.choose pc x w ctx xs cs log shelf))
      (assemble g reg pc x w ctx cs log shelf)) := by
  let σ := Generate.triple g reg (Schedule.choose pc x w ctx xs cs log shelf)
  have d : Proof Δ (.eq (.app (.proj 2) σ) (Decode.branch pc x w ctx xs cs log shelf)) :=
    (Proof.equation (.proj 2 σ)).eqTrans (raw _ _ _ _ _ _ en)
  have r1 := (unaryComp .rightCode _ σ d).eqTrans (pairFields.right _ _)
  have l1 := (unaryComp .leftCode _ σ r1).eqTrans (pairFields.left _ _)
  have r2 := (unaryComp .rightCode _ σ r1).eqTrans (pairFields.right _ _)
  have r3 := (unaryComp .rightCode _ σ r2).eqTrans (pairFields.right _ _)
  have l3 := (unaryComp .leftCode _ σ r3).eqTrans (pairFields.left _ _)
  have r4 := (unaryComp .rightCode _ σ r3).eqTrans (pairFields.right _ _)
  have r5 := (unaryComp .rightCode _ σ r4).eqTrans (pairFields.right _ _)
  have e := Test.termEq (Δ := Δ) (args g reg pc x w ctx cs log shelf) layout
  rw [inst] at e
  refine Proof.eqTrans ?_ e
  refine Proof.replaceArgs (f := Test.term layout) (xs := argumentTerms σ Prepare.selectors)
    (.equation (.comp _ Prepare.selectors σ)) ?_
  exact consEq (.equation (.proj 0 σ)) (consEq (.equation (.proj 1 σ))
    (consEq ((unaryComp .leftCode _ σ l1).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ σ l1).eqTrans (pairFields.right _ _))
    (consEq ((unaryComp .leftCode _ σ r2).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ σ l3).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ σ r4).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ σ r5).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ σ r5).eqTrans (pairFields.right _ _))
      (fun i => Fin.elim0 i)))))))))

end CollectRequest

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
