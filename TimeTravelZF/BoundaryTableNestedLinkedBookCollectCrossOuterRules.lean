import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterNarrow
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
def ruleAt (test scanner : Program 3) (u : Term n) :=
  let t := snd (snd u)
  TreeScan.enabled test scanner (snd (Replay.headPair t)) (fst (Replay.inputs t))

def ruleGate (test scanner : Program 3) : Program 1 := Inputs.Test.code (ruleAt test scanner (.var 0))

def detect (test scanner : Program 3) (u : Term n) :
    Inputs.Test.Reflects (Fin.cases u Fin.elim0) (ruleGate test scanner) (ruleAt test scanner u) := by
  have free : QuantifierFree (ruleAt test scanner (.var 0) (n := 1)) := .conj (.eq _ _) (.eq _ _)
  have ok := Inputs.Test.correct (Fin.cases u Fin.elim0) free
  have eq : (ruleAt test scanner (.var 0)).subst (Fin.cases u Fin.elim0) = ruleAt test scanner u := by
    simp only [ruleAt,TreeScan.enabled,TreeScan.ctx,TreeScan.branchValue,lhs,rhs,
      Replay.headPair,Replay.inputs,Replay.data,TreeScan.fields,hd,tl,fst,snd,Formula.subst,Term.subst_ternary,
      Term.subst_unary,Term.subst_one]
    rfl
  rw [eq] at ok
  exact ok

def reduceRows (u : Term n) :=
  let t := snd (snd u)
  narrowed (fst u) (fst (snd u)) (fst (Replay.headPair t)) (snd (Replay.headPair t))
    (fst (Replay.books t)) (fst t) (fst (Replay.data t)) (snd (Replay.books t))
    (fst (Replay.inputs t)) (snd (Replay.inputs t)) (fst (Replay.evidence t))

def reduceCode : Program 3 := Inputs.Test.term (reduceRows (.var 2))

def reduceEq (a j u : Term n) :
    Proof Δ (.eq (.ternary reduceCode a j u) (reduceRows u)) := by
  have h := Inputs.Test.termEq (Δ := Δ) (Generate.triple a j u) (reduceRows (.var 2))
  have eq : (reduceRows (.var 2)).subst (Generate.triple a j u) = reduceRows u := by
    simp only [reduceRows,narrowed,Branch.pack,Replay.pack,Decode.branch,Replay.headPair,Replay.books,
      Replay.data,Replay.inputs,Replay.evidence,Reindex.subset,TreeScan.argument,TreeScan.instr,TreeScan.fields,hd,
      padLabels,Travel.snoc,TreeScan.push,lhs,tl,pair,fst,snd,tagged,Term.subst_binary,
      Term.subst_ternary,Term.subst_unary,Term.subst_zero,numberSubst]
    rfl
  rw [eq] at h
  exact h

def reduction (old : Proof Δ (atBranch k init rest fallback scanner a table u))
    (ok : Proof Δ (restriction scanner (snd (Replay.headPair (snd (snd u))))
      (fst (Replay.inputs (snd (snd u)))))) :
    Proof Δ (advanced k init rest fallback scanner a table u (reduceRows u)) := by
  have top := Proof.refl (Δ := Δ) (reduceRows u)
  refine .conjIntro ?_ (replaceBound (leftField top).symmEq (.refl _) (withinSelf _))
  exact narrow (.conjLeft old) (.conjRight old) ok

def Restricts (test : Program 3) :=
  ∀ {m : Nat} {Γ : List (Formula m)} {scanner : Program 3} {x ctx : Term m},
    Proof Γ (TreeScan.enabled test scanner x ctx) → Proof Γ (restriction scanner x ctx)

def narrowSteps {test : Program 3} (rule : Restricts test) (k : Nat) (init : Program 1)
    (rest fallback scanner : Program 3) :
    Steps k init rest fallback scanner (ruleGate test scanner) reduceCode := by
  intro m Γ a table j t old _ hit
  exact transport (reduceEq a j t) (reduction old (rule ((detect test scanner t).take hit)))

def reduceLaw (k : Nat) (init : Program 1) (rest fallback scanner test : Program 3) (a table u : Term n) :=
  Formula.imp (atBranch k init rest fallback scanner a table u)
    (.imp (ruleAt test scanner u) (advanced k init rest fallback scanner a table u (reduceRows u)))

def keepInPRA (k d : Nat) (init : Program 1) (rest fallback scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (reduceLaw k init rest fallback scanner (Keep.rule d) (.var 2) (.var 1) (.var 0))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro (reduction (.logical (.premise (.succ .zero)))
    (keep d (.logical (.premise .zero)))))

def singleInPRA (k : Nat) (init : Program 1) (rest fallback scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (reduceLaw k init rest fallback scanner Single.rule (.var 2) (.var 1) (.var 0))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro (reduction (.logical (.premise (.succ .zero)))
    (single (.logical (.premise .zero)))))

def freshInPRA (k : Nat) (init : Program 1) (rest fallback scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (reduceLaw k init rest fallback scanner TreeScan.Fresh.keepRule (.var 2) (.var 1) (.var 0))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro (reduction (.logical (.premise (.succ .zero)))
    (fresh (.logical (.premise .zero)))))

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
