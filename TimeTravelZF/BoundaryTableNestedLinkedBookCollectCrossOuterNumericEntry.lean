import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterNumericPriority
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

def accepts (scanner : Program 3) (Γ : Aux.Ctx) (A : Aux.F) (x g : Term n) :=
  let d := val (form A)
  Formula.conj (.eq (val (Library.Encode.env Γ)) g)
    (.conj (.eq x (unaryCell 8 d g (lhs x)))
      (.conj (mem g (tagTerm 11 d)) (TreeScan.provesAt scanner (lhs x) (context Γ d))))

def siteKey (scanner : Program 3) (Γ : Aux.Ctx) (A : Aux.F) :=
  Inputs.Test.code (accepts scanner Γ A (.var 0) (.var 1) (n := 2))

def detect (scanner : Program 3) (Γ : Aux.Ctx) (A : Aux.F) (x g : Term n) :
    Inputs.Test.Reflects (Fin.cases x (Fin.cases g Fin.elim0)) (siteKey scanner Γ A)
      (accepts scanner Γ A x g) := by
  have free : QuantifierFree (accepts scanner Γ A (.var 0) (.var 1) (n := 2)) :=
    .conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _)))
  have ok := Inputs.Test.correct (Fin.cases x (Fin.cases g Fin.elim0)) free
  have e : (accepts scanner Γ A (.var 0) (.var 1)).subst (Fin.cases x (Fin.cases g Fin.elim0)) =
      accepts scanner Γ A x g := by
    simp only [accepts,unaryCell,Stock.cellTerm,tagTerm,mem,TreeScan.provesAt,context,
      TreeScan.push,val,lhs,tl,Formula.subst,Term.subst_binary,Term.subst_unary,
      Term.subst_one,Term.subst_zero,numberSubst]
    rfl
  rw [e] at ok
  exact ok

def binderRows (Γ : Aux.Ctx) (A : Aux.F) (u : Term n) :=
  let t := snd (snd u)
  destination Γ (val (form A)) (fst u) (fst (snd u)) (fst (Replay.headPair t)) (snd (Replay.headPair t))
    (fst (Replay.books t)) (fst t) (fst (Replay.data t)) (snd (Replay.books t))
    (fst (Replay.inputs t)) (snd (Replay.inputs t)) (fst (Replay.evidence t))

def binderCode (Γ : Aux.Ctx) (A : Aux.F) : Program 3 := Inputs.Test.term (binderRows Γ A (.var 2))

def binderEq (Γ : Aux.Ctx) (A : Aux.F) (a j u : Term n) :
    Proof Δ (.eq (.ternary (binderCode Γ A) a j u) (binderRows Γ A u)) := by
  have h := Inputs.Test.termEq (Δ := Δ) (Generate.triple a j u) (binderRows Γ A (.var 2))
  have eq : (binderRows Γ A (.var 2)).subst (Generate.triple a j u) = binderRows Γ A u := by
    simp only [binderRows,destination,Branch.pack,next,Decode.branch,Replay.headPair,Replay.books,
      Replay.data,Replay.inputs,Replay.evidence,env,context,values,trees,substTrees,pick,val,Env.extended,Inputs.pick,Env.get,Exit.pos,tagTerm,rhs,
      padLabels,Travel.snoc,TreeScan.push,lhs,tl,pair,fst,snd,tagged,Term.subst_binary,
      Term.subst_unary,Term.subst_zero,numberSubst]
    rfl
  rw [eq] at h
  exact h


def witness (k : Nat) (init : Program 1) (rest scanner : Program 3)
    (Γ : Aux.Ctx) (A : Aux.F) : Entry k init rest scanner where
  key := siteKey scanner Γ A
  reply := witnessCode Γ A
  shadow := fun _ => binderCode Γ A
  correct := by
    intro m Ξ fallback a table j u old _ hit route
    have ok := (detect scanner Γ A (subject u) (Read.context u)).take
      ((gateEq _ _).symmEq.eqTrans hit)
    have data := Proof.conjRight ok
    refine transport (binderEq Γ A a j u) ?_
    have top := Proof.refl (Δ := Ξ) (binderRows Γ A u)
    refine Proof.conjIntro ?_ (replaceBound (leftField top).symmEq (.refl _) (withinSelf _))
    refine descend (A₀ := A) (Γ := Γ) (Proof.conjLeft ok) (.conjLeft old) (.conjRight old)
      (.conjLeft data) (.conjLeft (.conjRight data)) (.conjRight (.conjRight data)) ?_
    intro i v g reg
    exact (route i v g reg).eqTrans (witnessEq Γ A i v g reg _ _ _ _ _ _ _ _)

def recognized {o m : Nat} {t₀ : Aux.Tree}
    (at₀ : Quoted.At k Δ u ⟨.witnessN A₀ t₀,o,m,Γ⟩) :
    Proof Δ (enabledAt (gate (witness k init rest (Theory.Compile.TowerReplay.rules k.pred) Γ A₀).key) u) :=
  (gateEq _ _).eqTrans ((detect _ Γ A₀ _ _).give (.conjIntro at₀.same (Quoted.numberWitness at₀)))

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
