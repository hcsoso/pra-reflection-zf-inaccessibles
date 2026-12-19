import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterWitness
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
def inserted
    (enabled : Proof Δ (TreeScan.enabled insertedRule scanner x ctx)) :
    Proof Δ (restriction scanner x ctx) := by
  have details := insertedElim enabled
  have cell := Proof.conjLeft (Proof.conjRight details)
  let t := tl (tl ctx)
  have diag : Proof Δ (Travel.sub t t) := .conjLeft (diagonalLaw.prove diagonalRules t .zero .zero)
  have inc : Proof Δ (Travel.sub (withoutSecond ctx) ctx) :=
    (mapTwo Lists.included (.refl _) (Proof.conjLeft details)).eqTrans
      (subCons (memHead _ _) (Travel.weaken (hd ctx) (Travel.weaken (hd (tl ctx)) diag)))
  have eq : Proof Δ (.eq (TreeScan.argument x) (withoutSecond ctx)) :=
    (mapOne .rightCode (mapOne .pred (mapOne .leftCode (mapOne .rightCode
      (mapOne .leftCode (mapOne .pred cell)))))).eqTrans (cellArgument _ _ _ _ _ _)
  exact .conjIntro (cell.eqTrans (mapTwo .nodeCode
    (mapTwo .pairCode (.refl .one) (mapTwo .pairCode (mapTwo .nodeCode (.refl _) eq.symmEq)
      (.refl _))) (.refl _))) (.conjIntro ((mapTwo Lists.included eq (.refl _)).eqTrans inc)
    ((mapTwo (TreeScan.checkAt scanner) (.refl _) eq).eqTrans (.conjRight (.conjRight details))))

def insertedInPRA (k : Nat) (init : Program 1) (rest fallback scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (reduceLaw k init rest fallback scanner insertedRule (.var 2) (.var 1) (.var 0))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro (reduction (.logical (.premise (.succ .zero)))
    (inserted (.logical (.premise .zero)))))

def binderRows (u : Term n) :=
  let t := snd (snd u)
  openedBinder (fst u) (fst (snd u)) (fst (Replay.headPair t)) (snd (Replay.headPair t))
    (fst (Replay.books t)) (fst t) (fst (Replay.data t)) (snd (Replay.books t))
    (fst (Replay.inputs t)) (snd (Replay.inputs t)) (fst (Replay.evidence t))

def binderCode : Program 3 := Inputs.Test.term (binderRows (.var 2))

def binderEq (a j u : Term n) :
    Proof Δ (.eq (.ternary binderCode a j u) (binderRows u)) := by
  have h := Inputs.Test.termEq (Δ := Δ) (Generate.triple a j u) (binderRows (.var 2))
  have eq : (binderRows (.var 2)).subst (Generate.triple a j u) = binderRows u := by
    simp only [binderRows,openedBinder,Branch.pack,Thin.Raise.next,Decode.branch,Replay.headPair,Replay.books,
      Replay.data,Replay.inputs,Replay.evidence,Thin.Raise.witness,Thin.Raise.tailTrees,Path.Retain.Rows.arg,DynamicRows.cells,Travel.mapped,Grid.indices,size,Env.extended,imageOf,Inputs.pick,Env.get,Exit.pos,tagTerm,rhs,TreeScan.argument,TreeScan.instr,TreeScan.fields,hd,
      padLabels,Travel.snoc,TreeScan.push,lhs,tl,pair,fst,snd,tagged,Term.subst_binary,
      Term.subst_unary,Term.subst_zero,numberSubst]
    rfl
  rw [eq] at h
  exact h

def witnessStep (old : Proof Δ (atBranch k init rest fallback Replace.scanner a table u))
    (ok : Proof Δ (ruleAt witnessRule Replace.scanner u)) :
    Proof Δ (advanced k init rest fallback Replace.scanner a table u (binderRows u)) := by
  have top := Proof.refl (Δ := Δ) (binderRows u)
  refine .conjIntro ?_ (replaceBound (leftField top).symmEq (.refl _) (withinSelf _))
  exact witness (.conjLeft old) (.conjRight old) ok


def witnessSteps (k : Nat) (init : Program 1) (rest fallback : Program 3) :
    Steps k init rest fallback Replace.scanner (ruleGate witnessRule Replace.scanner) binderCode := by
  intro m Γ a table j t old _ hit
  exact transport (binderEq a j t) (witnessStep old ((detect witnessRule Replace.scanner t).take hit))

def witnessLaw (k : Nat) (init : Program 1) (rest fallback : Program 3) (a table j u : Term n) :=
  Formula.imp (atBranch k init rest fallback Replace.scanner a table u)
    (.imp (enabledAt (ruleGate witnessRule Replace.scanner) u)
      (advanced k init rest fallback Replace.scanner a table u (.ternary binderCode a j u)))

def witnessInPRA (k : Nat) (init : Program 1) (rest fallback : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (witnessLaw k init rest fallback (.var 3) (.var 2) (.var 1) (.var 0)))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro (transport (binderEq (.var 3) (.var 1) (.var 0)) (witnessStep (k := k) (init := init) (rest := rest) (fallback := fallback)  (table := .var 2) (a := .var 3) (u := .var 0) (.logical (.premise (.succ .zero)))
    ((detect witnessRule Replace.scanner (.var 0)).take (.logical (.premise .zero))))))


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
