import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossLinked
import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyLeftFirstReserve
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

namespace Cross
namespace Check
open Support.Check (rep)
open Reindex
variable {args vals certs : Term n}
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

/-- The archived pivot retains its original credit even when the active
endpoints have been copied and their credits have decreased. -/
def creditAt (k : Nat) (t u : Term n) :=
  Return.credit (atDot k u (Annotation.origin t))

def atRecord (k : Nat) (t u : Term n) :=
  Formula.imp (.eq (Annotation.left t) .zero)
    (.imp (.eq (Service.mode t) (.numeral 5)) (saved k (creditAt k t u) u (Annotation.frame t)))

def rule (k : Nat) (f z : Term n) :=
  Formula.imp (.eq (hd f) (.numeral 8)) (atRecord k (note z) (Shelf.saved z))

def schema (k : Nat) : Formula 2 := rule k (.var 0) (.var 1)
def values (f z : Term n) : Fin 2 → Term n := Fin.cases f (Fin.cases z Fin.elim0)

theorem free : QuantifierFree (schema k) := by
  repeat' first | apply QuantifierFree.imp | apply QuantifierFree.conj | apply QuantifierFree.eq
theorem inst (f z : Term n) : (schema k).subst (values f z) = rule k f z := by
  simp only [schema,values,rule,atRecord,note,noteAt,Shelf.saved,Annotation.left,Annotation.frame,
    Service.mode,Support.Check.which,saved,roofs,prior,tick,creditAt,atDot,Return.credit,Annotation.origin,Support.Check.chosen,Env.get,tl,Exit.key,Frame.fuel,controls,Internal.lower,inBoard,width,Pages.dotAt,Return.ordinary,dot,Grid.indices,down,History.numberSubst,rep,Env.obj,companions,mem,hd,pair,fst,snd,
    Formula.subst,Term.subst_binary,Term.subst_ternary,Term.subst_unary,Term.numeral,
    Term.subst_zero,Term.subst_one,Term.subst,Fin.cases_zero]
  all_goals rfl

def fields : Arguments 2 2 :=
  .cons (leftCode.apply₁ (.proj 0)) (.cons (rightCode.apply₁ (rightCode.apply₁ (.proj 0))) .nil)

def test (k : Nat) : Program 2 := .comp (Inputs.Test.code (schema k)) fields

def equation (k : Nat) (d f x z : Term n) :
    Proof Δ (.eq (.binary (test k) (pair f (pair x z)) d) (.app (Inputs.Test.code (schema k)) (values f z))) := by
  let ys := values (pair f (pair x z)) d
  have src : Proof Δ (.eq (.app (.proj 0) ys) (pair f (pair x z))) := .equation (.proj 0 ys)
  have left := (unaryComp .leftCode _ ys src).eqTrans (pairFields.left _ _)
  have right := (unaryComp .rightCode _ ys src).eqTrans (pairFields.right _ _)
  have tail := (unaryComp .rightCode _ ys right).eqTrans (pairFields.right _ _)
  exact Proof.replaceArgs (f := Inputs.Test.code (schema k)) (xs := argumentTerms ys fields)
    (ys := values f z) (.equation (.comp _ fields ys))
    (Annotation.consEq left (Annotation.consEq tail (fun i => Fin.elim0 i)))

def give (d x : Term n) (h : Proof Δ (rule k f z)) :
    Proof Δ (Inputs.row (test k) d f x z) := by
  rw [← inst] at h
  exact (equation k _ _ _ _).eqTrans ((Inputs.Test.correct _ free).give h)

def take (h : Proof Δ (Inputs.row (test k) d f x z)) : Proof Δ (rule k f z) := by
  have ok := (Inputs.Test.correct _ free).take ((equation k _ _ _ _).symmEq.eqTrans h)
  rw [inst] at ok
  exact ok

def rows (k : Nat) (s w ctx xs cs : Term n) :=
  Parametric.Checked.checks (test k) .zero .zero s .zero w ctx xs cs

def select (old : Proof Δ (rows k s w args vals certs))
    (hit : Proof Δ (mem args (Exit.neg f))) :
    Proof Δ (atRecord k (note (selectedKey args certs f)) (Shelf.saved (selectedKey args certs f))) := by
  have entry := Parametric.Checked.take (Proof.conjRight (Proof.conjRight (Inputs.select old hit)))
  have row := take (Parametric.active (Proof.conjLeft entry))
  exact .impElim row (headEq _ _)

def empty (k : Nat) (s w : Term n) : Proof Δ (rows k s w .zero .zero .zero) := Inputs.initial _ _

def insert (old : Proof Δ (rows k s w args vals certs))
    (new : Proof Δ (Parametric.valid (test k) .zero .zero s .zero w f x c)) :
    Proof Δ (rows k s w (TreeScan.push f args) (TreeScan.push x vals) (TreeScan.push c certs)) := by
  have e := (Parametric.ownerEq new).symmEq
  have h := mapOne bindings e
  exact Inputs.extend old (Parametric.Checked.give
    (.conjIntro (Parametric.relabel e (.refl _) (.refl _) new)
      (.conjIntro (mapOne .leftCode h) (mapOne .rightCode h))))

def restrict (old : Proof Δ (rows k s w args vals certs))
    (sub : Proof Δ (Travel.sub ctx args)) :
    Proof Δ (rows k s w ctx (Reindex.subset args ctx vals) (Reindex.subset args ctx certs)) :=
  Inputs.keep old sub


def packetGuard (k : Nat) : Path.Retain.TagReturn.Guard where
  op := test k
  positive := fun ne => give _ _ (ProofTree.inactive ne)
  change := by
    intro n Γ d e g f x z eq old
    exact give _ _ (.impIntro (.impElim (PRA.under _ (take old)) ((PRA.under _ eq).eqTrans assumeEq)))

end Check
end Cross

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
