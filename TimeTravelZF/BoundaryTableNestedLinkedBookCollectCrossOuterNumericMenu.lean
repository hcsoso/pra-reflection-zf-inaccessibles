import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterNumericStep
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
namespace Vault
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair
open Support.Check (rep)
open Collection.Service (modeCode modeEq)
variable {args vals certs origin : Term n} {other alternate : Program 3}
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
open Shelf (liveTree returnedTree)
open Support.Check.Scope (argsOf bodyOf)
open Support.Check (chosen)
variable {tape : Term n} {ρ : Program 2}
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (returned)
open Annotation (consEq)
open Store (frameOf)
open Reindex
namespace Outer
open Answer.Queue (decision)
open Branch (atBranch)
variable {gate₀ : Program 1} {step₀ : Program 3}
namespace Numeric
open Source.Quote (form)
open Cert.Vault.Correspondence (agreement)
open Library.Partial (Walk.code)
open Path.Retain (TagReturn.Guard)
open ProofTree.Context (owner equalEnv)
variable {A₀ : Aux.F} {σ₀ : Nat → Aux.Num}
namespace Menu
open TreeScan.Orient (selectYes selectNo)
open Forward (tickets)
open Read (subject)
variable {test₀ : Program 2}

/-- Feed the same two fields to a gate during replay and during a move. -/
def gate (p : Program 2) : Program 1 :=
  Inputs.Test.term (.binary p (subject (.var 0)) (Read.context (.var 0)))

def test (p : Program 2) : Program 3 :=
  Response.compile (.binary p (.var 4) (.var 6))

def gateEq (p : Program 2) (u : Term n) :
    Proof Δ (.eq (.unary (gate p) u) (.binary p (subject u) (Read.context u))) := by
  have e := Inputs.Test.termEq (Δ := Δ) (Fin.cases u Fin.elim0)
    (.binary p (subject (.var 0)) (Read.context (.var 0)))
  simp only [subject,Read.context,Replay.headPair,Replay.inputs,Replay.data,
    fst,snd,Term.subst_binary,Term.subst_unary,Term.subst,Fin.cases_zero] at e
  exact e

def originAt (u : Term n) :=
  let t := snd (snd u)
  Decode.branch (fst (Replay.headPair t)) (subject u) (fst (Replay.data t)) (Read.context u)
    (snd (Replay.inputs t)) (fst (Replay.evidence t)) (fst (Replay.books t)) (snd (Replay.books t))

def arguments (u i v g r : Term n) := Generate.triple (pair i r) (pair v (originAt u)) g

def agrees (p : Program 2) (u i v g r : Term n) :
    Proof Δ (.eq (.app (test p) (arguments u i v g r)) (.unary (gate p) u)) := by
  let t := snd (snd u)
  have e := Response.read (Δ := Δ) (.binary p (.var 4) (.var 6)) i v g r
    (fst (Replay.headPair t)) (subject u) (fst (Replay.data t)) (Read.context u)
    (snd (Replay.inputs t)) (fst (Replay.evidence t)) (fst (Replay.books t)) (snd (Replay.books t))
  rw [Term.subst_binary] at e
  exact e.eqTrans (gateEq p u).symmEq

def Routes (Δ : List (Formula n)) (u : Term n) (fallback cmd : Program 3) :=
  ∀ (i v g r : Term n), Proof Δ (.eq (.app fallback (arguments u i v g r))
    (.app cmd (arguments u i v g r)))

def underRoute {cmd : Program 3} (A : Formula n) (h : Routes Δ u fallback cmd) :
    Routes (A :: Δ) u fallback cmd := fun i v g r => PRA.under A (h i v g r)

structure Entry (k : Nat) (init : Program 1) (rest scanner : Program 3) where
  key : Program 2
  reply : Program 3
  shadow : Program 3 → Program 3
  correct : ∀ {m : Nat} {Ξ : List (Formula m)} {fallback : Program 3} {a table j u : Term m},
    Proof Ξ (atBranch k init (tickets rest) fallback scanner a table u) →
    Proof Ξ (missed k init (tickets rest) fallback a j) →
    Proof Ξ (enabledAt (gate key) u) →
    Routes Ξ u fallback reply →
    Proof Ξ (advanced k init (tickets rest) fallback scanner a table u (.ternary (shadow fallback) a j u))

def install (E : Entry k init rest scanner) : Handler k init (tickets rest) E.reply scanner where
  gate := gate E.key
  program := E.shadow E.reply
  correct := by
    intro m Ξ a table j t old no yes
    exact E.correct old no yes (fun _ _ _ _ => .refl _)

end Menu
end Numeric
end Outer
end Vault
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
