import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyRoute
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

namespace Replay
namespace SetReply
open Reindex
open Shelf (liveTree returnedTree)
open Support.Check.Origin (insMatrix colMatrix colHole)
open Support.Check.Scope (bodyOf argsOf)
variable {args vals certs origin : Term n} {fallback other alternate : Program 3}

namespace Ticket
variable {tape : Term n} {ρ : Program 2}
open Support.Check.Origin (label)

namespace Credit
variable {refs : Term n}

/-- A zero-address insertion must leave enough fuel for its later pair draw.
The log fixes the page even when the active denial is copied. -/
def condition (u l w : Term n) :=
  Formula.imp (.eq l .zero) (.imp (.eq (Support.Check.which w) (.numeral 4))
    (nonzeroTerm (fst (snd (snd u)))))

def template : Formula 5 := condition (.var 2) (.var 3) (.var 4)
theorem freeRow : QuantifierFree template := by
  repeat' first | apply QuantifierFree.imp | exact .falsum | exact .eq _ _

theorem substRow (N g u l w : Term n) :
    template.subst (Links.values N g u l w) = condition u l w := by
  simp only [template,condition,Support.Check.which,nonzeroTerm,Formula.neg,hd,fst,snd,
    Formula.subst,Term.subst_unary,Term.subst_zero,Term.numeral,Term.subst]
  all_goals rfl

def inspect : Program 2 := .comp (Test.code template) Support.Check.fields

def equation (N g idx₀ f j v pc l w u ctx xs a refs : Term n) :
    let row := Mixed.item idx₀ f j v pc l w u ctx xs a refs
    Proof Δ (.eq (.binary inspect row (pair N g))
      (.app (Test.code template) (Links.values N g u l w))) := by
  let row := Mixed.item idx₀ f j v pc l w u ctx xs a refs
  let ys : Fin 2 → Term n := Fin.cases row (Fin.cases (pair N g) Fin.elim0)
  have data : Proof Δ (.eq (.app (.proj 0) ys) row) := .equation (.proj 0 ys)
  have params : Proof Δ (.eq (.app (.proj 1) ys) (pair N g)) := .equation (.proj 1 ys)
  have rest := (unaryComp .rightCode _ ys data).eqTrans (pairFields.right _ _)
  have mid := (unaryComp .rightCode _ ys rest).eqTrans (pairFields.right _ _)
  have info := (unaryComp .rightCode _ ys mid).eqTrans (pairFields.right _ _)
  have entry := (unaryComp .leftCode _ ys info).eqTrans (pairFields.left _ _)
  have id := (unaryComp .leftCode _ ys mid).eqTrans (pairFields.left _ _)
  have p1 := (unaryComp .rightCode _ ys id).eqTrans (pairFields.right _ _)
  have p2 := (unaryComp .rightCode _ ys p1).eqTrans (pairFields.right _ _)
  have p3 := (unaryComp .rightCode _ ys p2).eqTrans (pairFields.right _ _)
  refine Proof.replaceArgs (f := Test.code template) (xs := argumentTerms ys Support.Check.fields)
    (ys := Links.values N g u l w) (.equation (.comp _ Support.Check.fields ys)) ?_
  exact consEq ((unaryComp .leftCode _ ys params).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ ys params).eqTrans (pairFields.right _ _))
    (consEq ((unaryComp .leftCode _ ys entry).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys p3).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ ys p3).eqTrans (pairFields.right _ _))
      (fun i => Fin.elim0 i)))))

def encode (idx₀ f j v pc ctx xs a refs : Term n) (ok : Proof Δ (condition u l w)) :
    Proof Δ (Entries.valid inspect (pair N g) (Mixed.item idx₀ f j v pc l w u ctx xs a refs)) := by
  rw [← substRow N g] at ok
  exact (equation _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqTrans ((Test.correct _ freeRow).give ok)

variable {idx₀ : Term n}

def decode (ok : Proof Δ (Entries.valid inspect (pair N g)
    (Mixed.item idx₀ f j v pc l w u ctx xs a refs))) : Proof Δ (condition u l w) := by
  rw [← substRow N g]
  exact (Test.correct _ freeRow).take ((equation _ _ _ _ _ _ _ _ _ _ _ _ _ _).symmEq.eqTrans ok)

def funded (log : Term n) := Entries.allAt inspect log (pair .zero .zero)

def start : Proof Δ (funded .zero) := Entries.nil _ _

def add (old : Proof Δ (funded log)) (ok : Proof Δ (condition (Annotation.page t)
    (Annotation.left t) (Annotation.frame t))) (r : Term n) :
    Proof Δ (funded (snoc log (Links.target t r))) :=
  Entries.append old (encode _ _ _ _ _ _ _ _ _ ok)

def read (old : Proof Δ (funded log)) (hit : Proof Δ (pointsTo log bound f t r)) :
    Proof Δ (condition (Annotation.page t) (Annotation.left t) (Annotation.frame t)) :=
  decode (Entries.get old (.conjLeft (.conjRight hit)))

def fuelAtReturn
    (rows : Proof Δ (Shelf.valid k (header g).budget table
      (Batch.Mixed.now k policy g i).log (Batch.Mixed.now k policy g i).board log bound w args vals certs))
    (deny : Proof Δ (mem args (Exit.neg f)))
    (step : Proof Δ (Selected.linked k policy g i (selectedKey args certs f)))
    (paid : Proof Δ (funded log))
    (zero : Proof Δ (.eq (Annotation.left (note (selectedKey args certs f))) .zero))
    (tag : Proof Δ (.eq (Support.Check.which (Annotation.frame (note (selectedKey args certs f)))) (.numeral 4))) :
    Proof Δ (nonzeroTerm (Frame.fuel (Batch.Mixed.now k policy g (.unary .succ i)).board)) := by
  let src := Batch.Mixed.now k policy g i
  have old := Proof.conjRight (Shelf.fromContext rows deny)
  have info := Proof.conjRight (Proof.conjRight (Proof.conjRight old))
  have held := Proof.conjLeft info
  have id := Proof.conjLeft (Selected.identifyPage (src := src) held (Proof.conjLeft (Proof.conjRight info)))
  have hit := Proof.conjLeft (Proof.conjRight held)
  have live := Proof.impElim (Proof.impElim (read paid hit) zero) tag
  have board := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight step)))
  have ctl := Merge.controlEq (board.eqTrans (Merge.outputEq _ _ _ _))
  have eq := (mapOne .leftCode (mapOne .rightCode (mapOne .rightCode id))).eqTrans
    ((Opening.Birth.pageFuel _ _).eqTrans (mapOne .leftCode ctl).symmEq)
  exact .impIntro (.impElim (PRA.under _ live) ((PRA.under _ eq).eqTrans assumeEq))

end Credit
end Ticket
end SetReply
end Replay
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
