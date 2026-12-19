import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyLeftSecondReserve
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

namespace MobilePair
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

namespace Left
open Support.Check (rep)

namespace ReserveCheck
namespace Tape
open Track.Batch (Directed)

/-- Only the page body enters the reserve scan. Appending other pages
does not change the test on an earlier tape cell. -/
def project (a b u : Term n) : Directed (pair a u) (pair b u) where
  edge := by
    intro Γ i j h
    have tail := (pairFields.right (Γ := Γ) b u).eqTrans (pairFields.right a u).symmEq
    exact Travel.Agreement.transferSame (mapOne .leftCode tail)
      (mapOne .leftCode (mapOne .leftCode (mapOne .rightCode tail))) h

def carry (D : Directed (rise s) (rise t)) (old : Proof Δ (tree s y f x c)) :
    Proof Δ (tree t y f x c) := by
  refine Parametric.Transport.preserve ?_ old
  exact ⟨fun h => D.symmetric.edge h,fun h => give _ _ (take h)⟩

def replaceArchive (b : Term n) (old : Proof Δ (tree (pair a u) y f x c)) :
    Proof Δ (tree (pair b u) y f x c) := by
  refine carry ?_ old
  simp only [rise,pair,Term.rename_binary]
  exact project _ _ _

def restore (b a d v j z : Term n) (old : Proof Δ (tree (snapshot k p u) y f x c)) :
    Proof Δ (tree (snapshot k p (Merge.output k u b (Travel.fields a d v j z))) y f x c) := by
  refine carry ?_ old
  simp only [Preserve.riseSnapshot,Nested.risePaste]
  exact Saved.directed _ _ _ _ _ _ _ _ _

def accepts (u c : Term n) :=
  Formula.eq (Parametric.value test .zero .zero (pair .zero u) .zero c) .one

def row (z : Term n) :=
  Formula.imp (nonzeroTerm z) (accepts (fst (snd (rhs z))) (snd (snd (snd (fst (rhs z))))))

def schema : Formula 2 := row (.var 0)
def inspect := Inputs.Test.code schema
def valid (tape : Term n) := Entries.allAt inspect tape .zero

theorem free : QuantifierFree schema := .imp (.imp (.eq _ _) .falsum) (.eq _ _)

theorem inst (z : Term n) : schema.subst (values z .zero) = row z := by
  simp only [schema,row,accepts,nonzeroTerm,Formula.neg,Parametric.value,ProofTree.config,
    rhs,tl,fst,snd,pair,Formula.subst,Term.subst_binary,Term.subst_unary,
    Term.subst_zero,Term.subst_one,Term.subst,values,Fin.cases_zero]
  all_goals rfl

def encode (h : Proof Δ (row z)) : Proof Δ (Entries.valid inspect .zero z) := by
  rw [← inst] at h
  exact (Inputs.Test.correct (values z .zero) free).give h

def decode (h : Proof Δ (Entries.valid inspect .zero z)) : Proof Δ (row z) := by
  rw [← inst]
  exact (Inputs.Test.correct (values z .zero) free).take h

def empty : Proof Δ (valid .zero) :=
  (mapTwo (Inputs.check (Entries.step inspect)) sizeNil (.refl _)).eqTrans (Inputs.empty _ _)

def blank (old : Proof Δ (valid tape)) : Proof Δ (valid (Travel.snoc tape .zero)) :=
  Entries.append old (encode (.impIntro (.absurd (.impElim (branchAssumption _) (.refl _)))))

def change (eu : Proof Δ (.eq u v)) (ec : Proof Δ (.eq c d))
    (old : Proof Δ (accepts u c)) : Proof Δ (accepts v d) := by
  have page := mapTwo .pairCode (Proof.refl .zero) eu.symmEq
  have cfg := mapTwo .pairCode (Proof.refl .zero) (mapTwo .pairCode (.refl .zero)
    (mapTwo .pairCode page (.refl .zero)))
  exact (mapTwo (paramCourse (Parametric.step test)) ec.symmEq cfg).eqTrans old

def store (i j tick₁ : Term n) (old : Proof Δ (valid tape))
    (ok : Proof Δ (tree (pair ar u) w f x c)) :
    Proof Δ (valid (Travel.snoc tape (Seal.record tick₁ (Seal.payload i j (pair x c))
      (Seal.Records.body u w f c)))) := by
  have eq := tailEq (Δ := Δ) (.numeral 1)
    (pair tick₁ (pair (Seal.payload i j (pair x c)) (Seal.Records.body u w f c)))
  have rest := Annotation.tail eq
  have data := Annotation.head rest
  have block := Annotation.tail rest
  have cert := Annotation.tail (Annotation.tail (Annotation.tail data))
  have chk := change (Annotation.head block).symmEq cert.symmEq
    (Proof.conjRight (replaceArchive .zero ok))
  exact Entries.append old (encode (.impIntro (PRA.under _ chk)))

def fetch (old : Proof Δ (valid tape)) (hit : Proof Δ (Seal.ticket tape bound tick₁ x)) :
    Proof Δ (accepts (fst (Seal.content tape tick₁)) (snd (snd (snd x)))) := by
  have lookup := decode (Entries.get old (Proof.conjRight hit))
  have prior := Proof.impElim lookup (nodeLive _ _)
  have eq := tailEq (Δ := Δ) (.numeral 1) (pair tick₁ (pair x (Seal.content tape tick₁)))
  have rest := Annotation.tail eq
  have block := Annotation.tail rest
  exact change (mapOne .leftCode block)
    (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode (Annotation.head rest)))) prior

end Tape
end ReserveCheck
end Left
end MobilePair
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
