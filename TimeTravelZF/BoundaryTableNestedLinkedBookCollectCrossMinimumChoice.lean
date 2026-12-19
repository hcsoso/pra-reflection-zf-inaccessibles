import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossMinimumProgram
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
namespace Lower
open Left.Register (clock papers localData clauses)
open Service.Least (two formulas replies certificates)
open Ledger.Minimum.Gate (catalog)
namespace Select
open Service.Least
def ctxOfCall (t : Term n) := fst (fst (clauses t))
def csOf (t : Term n) := fst (snd (clauses t))
def keyOf (t : Term n) := fst (snd (snd (clauses t)))
def originOf (t : Term n) := snd (snd (snd (clauses t)))
def stackOf (t : Term n) := snd (snd (localData t))

def physical (k : Nat) (L : List Aux.F) (a t v : Term n) :=
  let q := Service.request v (ctxOfCall t) (csOf t) (keyOf t) (fst (papers t)) (stackOf t) (originOf t)
  Term.ternary (Search.program k L) (.unary .succ (clock t)) (pair v q) (SourceBudget.input k a)

def hit (k : Nat) (A : Aux.F) (a t u q : Term n) :=
  Formula.conj (Search.bodyMatches A (ctxOfCall t) (csOf t) (keyOf t))
    (.conj (.eq u (compute k A a t))
      (.eq q (Output.resume k A (SourceBudget.input k a) (ctxOfCall t) (csOf t) (keyOf t)
        (fst (papers t)) (stackOf t) (originOf t))))

def choices (k : Nat) (a t u q : Term n) : List Aux.F → Formula n
  | [] => .falsum
  | A :: tail => .imp (hit k A a t u q).neg (choices k a t u q tail)

def choose (L : List Aux.F) (v : Term n) {Γ : List (Formula n)}
    (ok : Proof Γ (Search.available (ctxOfCall t) (csOf t) (keyOf t) L))
    (reg : Proof Γ (.eq u (.binary (Lower.program k L) a t)))
    (cmd : Proof Γ (.eq q (physical k L a t v))) :
    Proof Γ (choices k a t u q L) := by
  match L with
  | [] => exact ok
  | A :: tail =>
    let g := SourceBudget.input k a
    let j := Term.unary .succ (clock t)
    let P := Formula.eq (.binary (Lower.test A) a t) .one
    have probe := Lower.testEq (Δ := Γ) A a t
    have same := (Search.checkEq (Δ := Γ) A j v g v (ctxOfCall t) (csOf t) (keyOf t)
      (fst (papers t)) (stackOf t) (originOf t)).eqTrans probe.symmEq
    refine TreeScan.Orient.split P ?_ ?_
    · have yes : Proof (P :: Γ) P := assumeEq
      have row : Proof (P :: Γ) (Search.bodyMatches A (ctxOfCall t) (csOf t) (keyOf t)) := by
        rw [← Search.subst]
        exact (Inputs.Test.correct _ (Search.free A)).take ((PRA.under P probe.symmEq).eqTrans yes)
      have out := Output.read (Δ := P :: Γ) k A j v g v (ctxOfCall t) (csOf t) (keyOf t)
        (fst (papers t)) (stackOf t) (originOf t)
      have eq := (PRA.under P cmd).eqTrans (TreeScan.Orient.selectYes (v := Search.program k tail)
        ((PRA.under P same).eqTrans yes) out)
      have next := (PRA.under P reg).eqTrans (TreeScan.Orient.selectYes (v := program k tail)
        yes (Lower.execute k A a t))
      have chosen : Proof (P :: Γ) (hit k A a t u q) := .conjIntro row (.conjIntro next eq)
      exact .impIntro (.absurd (.impElim (.logical (.premise .zero)) (PRA.under _ chosen)))
    · have no : Proof (P.neg :: Γ) P.neg := .logical (.premise .zero)
      have miss : Proof (P.neg :: Γ) (Search.bodyMatches A (ctxOfCall t) (csOf t) (keyOf t)).neg := by
        rw [← Search.subst]
        exact .impIntro (.impElim (PRA.under _ no) ((PRA.under _ (PRA.under P.neg probe)).eqTrans
          ((Inputs.Test.correct _ (Search.free A)).give (.logical (.premise .zero)))))
      have skip : Proof (P.neg :: Γ) (Search.available (ctxOfCall t) (csOf t) (keyOf t) tail) :=
        .impElim (PRA.under P.neg ok) miss
      have eq := (PRA.under P.neg cmd).eqTrans (TreeScan.Orient.selectNo (u := Output.program k A)
        (v := Search.program k tail) (.impIntro (.impElim (PRA.under _ no)
          ((PRA.under _ (PRA.under P.neg same.symmEq)).eqTrans assumeEq))) (.refl _))
      have next := (PRA.under P.neg reg).eqTrans (TreeScan.Orient.selectNo (u := machine k A)
        (v := program k tail) no (.refl _))
      exact .impIntro (PRA.under _ (choose tail v skip next eq))
termination_by structural L

def law (k : Nat) (L : List Aux.F) (a t v : Term n) :=
  Formula.imp (Search.available (ctxOfCall t) (csOf t) (keyOf t) L)
    (choices k a t (.binary (Lower.program k L) a t) (physical k L a t v) L)

def chooseInPRA (k : Nat) (L : List Aux.F) :
    Proof (n := 0) [] (.all (.all (.all (law k L (.var 2) (.var 1) (.var 0))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (choose L _ (.logical (.premise .zero)) (.refl _) (.refl _))

end Select
end Lower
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
