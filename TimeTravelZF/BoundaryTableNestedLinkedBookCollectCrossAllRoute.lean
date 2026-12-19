import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossAllClock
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
namespace ServiceLoop
open Left.Register (clock papers localData clauses)
open Answer.Queue (decision supported)
open Branch (send issue restart restartSubst atBranch enabled launch unpackReturn)

def endsAt (k : Nat) (init : Program 1) (rest fallback : Program 3) (a j u : Term n) :=
  loop k init rest fallback a (send u) j

theorem endsSubst {m : Nat} (σ : Fin n → Term m) (k : Nat) (init : Program 1)
    (rest fallback : Program 3) (a j u : Term n) :
    (endsAt k init rest fallback a j u).subst σ =
      endsAt k init rest fallback (a.subst σ) (j.subst σ) (u.subst σ) := by
  simp only [endsAt,loop,Branch.send,Branch.issue,Left.Register.pack,Decode.branch,tagged,TreeScan.argument,
    TreeScan.instr,TreeScan.fields,Replay.headPair,Replay.books,Replay.inputs,Replay.evidence,Replay.data,
    hd,tl,pair,fst,snd,Term.subst_binary,Term.subst_unary,numberSubst]
  all_goals rfl

def runCode (k : Nat) (init : Program 1) (rest fallback : Program 3) : Program 3 :=
  Inputs.Test.term (restart k (.var 0) (endsAt k init rest fallback (.var 0) (.var 1) (.var 2)))

def runEq (k : Nat) (init : Program 1) (rest fallback : Program 3) (a j u : Term n) :
    Proof Δ (.eq (.ternary (runCode k init rest fallback) a j u)
      (restart k a (endsAt k init rest fallback a j u))) := by
  have h := Inputs.Test.termEq (Δ := Δ) (Generate.triple a j u)
    (restart k (.var 0) (endsAt k init rest fallback (.var 0) (.var 1) (.var 2)))
  rw [restartSubst,endsSubst] at h
  exact h

def routed (k : Nat) (init : Program 1) (rest fallback scanner : Program 3) (a table j u : Term n) :=
  let v := endsAt k init rest fallback a j u
  let next := Term.ternary (runCode k init rest fallback) a j u
  Formula.conj (strong k init rest fallback scanner a table v)
    (.conj (Internal.lower (fst next) (.unary .succ (fst u)))
      (.imp (Answer.Queue.legal k init rest fallback a j).neg (atBranch k init rest fallback scanner a table next)))

def dispatch (j : Term n)
    (old : Proof Δ (atBranch k init rest fallback scanner a table u))
    (en : Proof Δ (Branch.enabled scanner (snd (snd u)))) :
    Proof Δ (routed k init rest fallback scanner a table j u) := by
  have first := Branch.launch old en
  have result := segment j first
  have final := Proof.conjLeft result
  have eq := runEq (Δ := Δ) k init rest fallback a j u
  have time := Proof.impElim (clockProof k init rest fallback scanner a table (send u) j)
    first
  have dest := (mapOne .leftCode eq).eqTrans (pairFields.left _ _)
  have start := Left.Register.stamp (Δ := Δ) (fst u) (fst (Replay.books (snd (snd u))))
    (fst (snd (snd u))) (fst (snd u)) (fst (Replay.data (snd (snd u)))) (snd (Replay.books (snd (snd u))))
    (fst (Replay.inputs (snd (snd u)))) (snd (Replay.inputs (snd (snd u)))) (fst (Replay.evidence (snd (snd u))))
    (Replay.Clash.subject (snd (snd u)))
    (Decode.branch (fst (Replay.headPair (snd (snd u)))) (snd (Replay.headPair (snd (snd u))))
      (fst (Replay.data (snd (snd u)))) (fst (Replay.inputs (snd (snd u)))) (snd (Replay.inputs (snd (snd u))))
      (fst (Replay.evidence (snd (snd u)))) (fst (Replay.books (snd (snd u)))) (snd (Replay.books (snd (snd u)))))
  refine .conjIntro final (.conjIntro (replaceBound dest.symmEq (mapOne .succ start) (incBound time)) (.impIntro ?_))
  let R := (Answer.Queue.legal k init rest fallback a j).neg
  have h := unpackReturn (PRA.under R final) (.impElim (PRA.under R (.conjRight result)) (.logical (.premise .zero)))
  have same := PRA.under R eq.symmEq
  exact Branch.change (mapOne .leftCode same) (mapOne .leftCode (mapOne .rightCode same))
    (mapOne .rightCode (mapOne .rightCode same)) h

def routeLaw (k : Nat) (init : Program 1) (rest fallback scanner : Program 3) (a table j u : Term n) :=
  Formula.imp (atBranch k init rest fallback scanner a table u)
    (.imp (Branch.enabled scanner (snd (snd u))) (routed k init rest fallback scanner a table j u))

def routeInPRA (k : Nat) (init : Program 1) (rest fallback scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (routeLaw k init rest fallback scanner
      (.var 3) (.var 2) (.var 1) (.var 0)))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro (dispatch (.var 1) (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))


end ServiceLoop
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
