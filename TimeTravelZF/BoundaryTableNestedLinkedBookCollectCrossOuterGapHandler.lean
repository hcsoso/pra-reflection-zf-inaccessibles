import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterGapCode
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
namespace GapLeaf
open Ledger ArithmeticLeaf
open Forward (issuing tickets respond)
open Source.Quote (addr)
open Library.Encode (ident)
open Theory.Compile.TowerReplay (rules)
open Path.Retain

namespace Op

def ownerAt (u : Term n) := fst (Replay.data (snd (snd u)))

def runAt (op : Op) (k : Nat) (init : Program 1) (rest fallback : Program 3) (a j u : Term n) (yes : Bool) :=
  Branch.restart k a (ServiceLoop.loop k init (tickets (chain rest)) fallback a (beginAt op u yes) j)

def result (op : Op) (k : Nat) (init : Program 1) (rest fallback : Program 3) (a j u : Term n) :=
  let r := runAt op k init rest fallback a j u
  choose op (ownerAt u) (r true) (r false)

def program (op : Op) (k : Nat) (init : Program 1) (rest fallback : Program 3) : Program 3 :=
  Inputs.Test.term (result op k init rest fallback (.var 0) (.var 1) (.var 2))

def equation (op : Op) (k : Nat) (init : Program 1) (rest fallback : Program 3) (a j u : Term n) :
    Proof Δ (.eq (.ternary (program op k init rest fallback) a j u)
      (result op k init rest fallback a j u)) := by
  have h := Inputs.Test.termEq (Δ := Δ) (Generate.triple a j u)
    (result op k init rest fallback (.var 0) (.var 1) (.var 2))
  unfold result at h
  simp only [chooseSubst,runAt,Branch.restartSubst,ServiceLoop.loop,pair,Term.subst_binary,beginSubst,ownerAt,Replay.data,fst,snd,Term.subst_unary] at h
  exact h




variable {op : Op} {o m : Nat}
def siteKey (op : Op) (Γ : Aux.Ctx) :=
  Inputs.Test.code (op.test Γ (.var 0) (.var 1) (n := 2))

def detect (op : Op) (Γ : Aux.Ctx) (x g : Term n) :
    Inputs.Test.Reflects (Fin.cases x (Fin.cases g Fin.elim0)) (op.siteKey Γ) (op.test Γ x g) := by
  have free : QuantifierFree (op.test Γ (.var 0) (.var 1) (n := 2)) := .conj (.eq _ _) (.eq _ _)
  have ok := Inputs.Test.correct (Fin.cases x (Fin.cases g Fin.elim0)) free
  have eq : (op.test Γ (.var 0) (.var 1)).subst (Fin.cases x (Fin.cases g Fin.elim0)) =
      op.test Γ x g := by
    simp only [test,val,Formula.subst,Term.subst_binary,Term.subst_zero]
    rfl
  rw [eq] at ok
  exact ok



def advance {yes : Bool} (ok : op.tree.check o m Γ = true)
    (old : Proof Δ (atBranch k init (tickets (chain rest)) fallback scanner a table u))
    (no : Proof Δ (missed k init (tickets (chain rest)) fallback a j))
    (data : Proof Δ (op.test Γ (Read.subject u) (Read.context u)))
    (route : Menu.Routes Δ u fallback op.replyCode)
    (choice : Proof Δ (op.branch (ownerAt u) yes)) :
    Proof Δ (advanced k init (tickets (chain rest)) fallback scanner a table u
      (.ternary (op.program k init rest fallback) a j u)) := by
  have same := (Proof.conjRight data).symmEq
  have sent : Proof Δ (strong k init (tickets (chain rest)) fallback scanner a table
      (beginAt op u yes)) := by
    refine ApplyNumber.afterPair (.conjLeft old) (.conjRight old)
      (draw data (.conjLeft old)) (denies ok same yes) ?_ ?_ ?_
    · intro i v g reg
      exact (route i v g reg).eqTrans (replyEq choice i v g reg _ _ _ _ _ _ _)
    · intro N p b rows
      exact supply ok same choice rows
    · intro N p b _ valid
      exact mobile op yes valid
  exact transport ((equation op k init rest fallback a j u).eqTrans
    (select choice (runAt op k init rest fallback a j u)))
    (ApplyNumber.finish sent (leftField (leftField (Proof.refl _))) no)

def handler (k : Nat) (init : Program 1) (rest scanner : Program 3)
    (ok : op.tree.check o m Γ = true) : Menu.Entry k init (chain rest) scanner where
  key := op.siteKey Γ
  reply := op.replyCode
  shadow := op.program k init rest
  correct := by
    intro m₀ Ξ fallback a table j u old no hit route
    have data := (detect op Γ (Read.subject u) (Read.context u)).take
      ((Menu.gateEq _ _).symmEq.eqTrans hit)
    let P := Formula.eq (input (ownerAt u) op) .zero
    exact TreeScan.Orient.split P
      (advance (yes := true) ok (PRA.under P old) (PRA.under P no)
        (PRA.under P data) (Menu.underRoute P route) (.logical (.premise .zero)))
      (advance (yes := false) ok (PRA.under P.neg old) (PRA.under P.neg no)
        (PRA.under P.neg data) (Menu.underRoute P.neg route) (.logical (.premise .zero)))

def recognized (ok : (op.tree).check o m Γ = true)
    (site : Proof Δ (op.test Γ (Read.subject u) (Read.context u))) :
    Proof Δ (enabledAt (Menu.gate (handler k init rest scanner ok).key) u) :=
  (Menu.gateEq _ _).eqTrans ((detect op Γ _ _).give site)


end Op

end GapLeaf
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
