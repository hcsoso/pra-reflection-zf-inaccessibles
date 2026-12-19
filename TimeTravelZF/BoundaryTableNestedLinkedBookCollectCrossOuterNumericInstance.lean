import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterNumericLaunch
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
namespace ApplyNumber
open Ledger
open Path.Retain
variable {term₀ : Aux.Num}

def beginAt (A : Aux.F) (t₀ : Aux.Num) (u : Term n) :=
  let t := snd (snd u)
  start A t₀ (fst u) (fst (snd u)) (fst (Replay.headPair t)) (snd (Replay.headPair t))
    (fst (Replay.books t)) (fst t) (fst (Replay.data t)) (snd (Replay.books t))
    (fst (Replay.inputs t)) (snd (Replay.inputs t)) (fst (Replay.evidence t))


theorem beginSubst {m : Nat} (σ : Fin n → Term m) (A : Aux.F) (t₀ : Aux.Num) (u : Term n) :
    (beginAt A t₀ u).subst σ = beginAt A t₀ (u.subst σ) := by
  simp only [beginAt,start,Left.Register.pack,items,replies,proofs,cert,body,goal,
    value,subject,Truth.value,TreeScan.node,Cert.header,Service.Least.Output.substRebuild,
    Decode.branch,tagged,Env.extended,Inputs.pick,Exit.pos,Env.get,tagTerm,TreeScan.push,
    Replay.headPair,Replay.books,Replay.inputs,Replay.evidence,Replay.data,padLabels,Travel.snoc,
    pair,val,fst,snd,Term.subst_unary,Term.subst_binary,Term.subst_zero,numberSubst]

def result (A : Aux.F) (t₀ : Aux.Num) (k : Nat) (init : Program 1) (rest fallback : Program 3) (a j u : Term n) :=
  Branch.restart k a (ServiceLoop.loop k init (Forward.tickets rest) fallback a (beginAt A t₀ u) j)

def program (A : Aux.F) (t₀ : Aux.Num) (k : Nat) (init : Program 1) (rest fallback : Program 3) : Program 3 :=
  Inputs.Test.term (result A t₀ k init rest fallback (.var 0) (.var 1) (.var 2))

def equation (A : Aux.F) (t₀ : Aux.Num) (k : Nat) (init : Program 1) (rest fallback : Program 3) (a j u : Term n) :
    Proof Δ (.eq (.ternary (program A t₀ k init rest fallback) a j u)
      (result A t₀ k init rest fallback a j u)) := by
  have h := Inputs.Test.termEq (Δ := Δ) (Generate.triple a j u)
    (result A t₀ k init rest fallback (.var 0) (.var 1) (.var 2))
  unfold result at h
  simp only [Branch.restartSubst,ServiceLoop.loop,pair,Term.subst_binary,beginSubst] at h
  exact h


def accepts (A : Aux.F) (t : Aux.Num) (x g : Term n) :=
  let y := subject A t
  Formula.conj (.eq x (unaryCell 9 (pair (val (form A)) (val (num t))) g
    (clashCell y (deniedCtx y g)))) (.conj (mem g (Exit.neg (goal A))) (mem g y))

def siteKey (A : Aux.F) (t : Aux.Num) :=
  Inputs.Test.code (accepts A t (.var 0) (.var 1) (n := 2))

def detect (A : Aux.F) (t : Aux.Num) (x g : Term n) :
    Inputs.Test.Reflects (Fin.cases x (Fin.cases g Fin.elim0)) (siteKey A t) (accepts A t x g) := by
  have free : QuantifierFree (accepts A t (.var 0) (.var 1) (n := 2)) :=
    .conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))
  have ok := Inputs.Test.correct (Fin.cases x (Fin.cases g Fin.elim0)) free
  have e : (accepts A t (.var 0) (.var 1)).subst (Fin.cases x (Fin.cases g Fin.elim0)) =
      accepts A t x g := by
    simp only [accepts,unaryCell,Stock.cellTerm,tagTerm,mem,subject,goal,Exit.neg,
      clashCell,deniedCtx,TreeScan.push,val,pair,Formula.subst,Term.subst_binary,
      Term.subst_one,Term.subst_zero,numberSubst]
    rfl
  rw [e] at ok
  exact ok

def instanceEntry (k : Nat) (init : Program 1) (rest scanner : Program 3)
    (A : Aux.F) (t₀ : Aux.Num) : Menu.Entry k init rest scanner where
  key := siteKey A t₀
  reply := replyCode A t₀
  shadow := program A t₀ k init rest
  correct := by
    intro m Ξ fallback a table j u old no hit route
    have ok := (detect A t₀ (Read.subject u) (Read.context u)).take
      ((Menu.gateEq _ _).symmEq.eqTrans hit)
    have sent : Proof Ξ (strong k init (Forward.tickets rest) fallback scanner a table (beginAt A t₀ u)) := by
      refine beginCall A t₀ (.conjLeft old) (.conjRight old) (.conjLeft ok)
        (.conjLeft (.conjRight ok)) (.conjRight (.conjRight ok)) ?_
      intro i v g reg
      exact (route i v g reg).eqTrans (replyEq A t₀ i v g reg _ _ _ _ _ _ _ _)
    exact transport (equation A t₀ k init rest fallback a j u)
      (finish sent (leftField (leftField (Proof.refl _))) no)

def recognized {o m : Nat} {t₀ : Aux.Tree}
    (at₀ : Quoted.At k Δ u ⟨.instanceN A₀ term₀ t₀,o,m,Γ⟩) :
    Proof Δ (enabledAt (Menu.gate
      (instanceEntry k init rest (Theory.Compile.TowerReplay.rules k.pred) A₀ term₀).key) u) := by
  have data := Quoted.numberInstance at₀
  have both := Proof.conjRight data
  have pos := Proof.conjRight both
  have hit := (mapTwo Lists.member (.refl _) (Proof.conjRight pos).symmEq).eqTrans (Proof.conjLeft pos)
  exact (Menu.gateEq _ _).eqTrans ((detect A₀ term₀ _ _).give
    (.conjIntro (.conjLeft data) (.conjIntro (.conjLeft both) hit)))

end ApplyNumber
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
