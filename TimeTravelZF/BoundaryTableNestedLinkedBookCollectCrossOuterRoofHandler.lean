import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterRoofCode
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
namespace Common
open Ledger
open Path.Retain
open Forward (issuing tickets respond)
open Theory.Compile.TowerReplay (rules)

def beginCall
    (old : Proof Δ (Replay.active k init (issuing k (tickets (chain k rest))) (respond k fallback)
      scanner a i table pc x log labels w shelf ctx xs cs))
    (safe : Proof Δ (Branch.guards k (Block.policyAt k init (issuing k (tickets (chain k rest)))
      (respond k fallback)) a i table log labels tape w shelf ctx xs cs))
    (hit : Proof Δ (enabled x ctx))
    (route : ∀ (i v g reg : Term n), Proof Δ (.eq
      (.ternary fallback (pair i reg) (pair v (Decode.branch pc x w ctx xs cs log shelf)) g)
      (request k reg pc x w ctx xs cs log shelf))) :
    Proof Δ (strong k init (tickets (chain k rest)) fallback scanner a table
      (start k (register k init rest fallback a i) i tape pc x log labels w shelf ctx xs cs)) := by
  have pulse := play hit old
  have denied := Proof.conjRight (Cert.Vault.roofFacts hit)
  have ready := Replay.recover old
  have pre := Proof.conjLeft ready
  have r := Proof.conjLeft pre
  have cur := Proof.conjLeft (Proof.conjLeft r)
  have len := Proof.conjLeft (Proof.conjRight (Proof.conjRight cur))
  have move := Proof.conjLeft pulse
  have rows := Common.carried move len (.conjLeft (.conjRight (.conjRight r)))
    (.conjLeft (.conjRight (.conjRight pre)))
  have site := Proof.conjLeft (Proof.conjRight r)
  have frame := Proof.conjRight (Proof.conjRight (Proof.conjRight site))
  have level := Proof.conjLeft (Proof.conjRight (Proof.conjRight frame))
  have grade := Proof.conjLeft (Proof.conjRight (Proof.conjRight
    (Proof.conjRight (Proof.conjRight move))))
  have saved := Proof.conjRight pulse
  have cmd := (Proof.conjRight (Proof.conjRight saved)).eqTrans (route _ _ _ _)
  have guard := carry old move safe
  have checked := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight
    (Proof.conjRight (Proof.conjRight (Proof.conjRight guard))))))
  have deep := Proof.conjRight ready
  have pts := Endpoints.fromDenial (Proof.conjLeft (Proof.conjRight (Proof.conjRight r))) denied
  have ins := supply (.conjIntro (.conjLeft rows)
    (.conjIntro (.conjRight rows) (.conjRight deep))) (selfAt move) (ceiling move)
    (coverEdge move (.conjLeft pts)) (coverEdge move (.conjRight pts))
  exact ApplyNumber.launch (other := Driver.dispatch k) (rest := Driver.tailAt k (tickets (chain k rest)))
    (alternate := Driver.response k) (fallback := decision k fallback)
    (.conjIntro (.conjLeft saved) (.conjIntro (.conjLeft (.conjRight saved))
      (.conjIntro (replaceBound grade.symmEq (.refl _) level) cmd))) guard
    (.conjIntro ins (.conjIntro (.conjLeft deep) (.conjIntro (memTail _ denied) (memHead _ _))))
    (protect checked (selfAt move))


def siteKey := Inputs.Test.code (enabled (.var 0) (.var 1) (n := 2))

def detect (x g : Term n) :
    Inputs.Test.Reflects (Fin.cases x (Fin.cases g Fin.elim0)) siteKey (enabled x g) := by
  have free : QuantifierFree (enabled (.var 0) (.var 1) (n := 2)) := .conj (.eq _ _) (.eq _ _)
  have ok := Inputs.Test.correct (Fin.cases x (Fin.cases g Fin.elim0)) free
  have eq : (enabled (.var 0) (.var 1)).subst (Fin.cases x (Fin.cases g Fin.elim0)) =
      enabled x g := by
    simp only [enabled,TreeScan.enabled,TreeScan.ctx,TreeScan.branchValue,lhs,rhs,
      TreeScan.fields,hd,tl,Formula.subst,Term.subst_ternary,Term.subst_unary,Term.subst_one]
    rfl
  rw [eq] at ok
  exact ok


def handler (k : Nat) (init : Program 1) (rest scanner : Program 3) :
    Menu.Entry k init (chain k rest) scanner where
  key := siteKey
  reply := replyCode k
  shadow := program k init rest
  correct := by
    intro m₀ Ξ fallback a table j u old no hit route
    have data := (detect (Read.subject u) (Read.context u)).take
      ((Menu.gateEq _ _).symmEq.eqTrans hit)
    have sent : Proof Ξ (strong k init (tickets (chain k rest)) fallback scanner a table
        (beginAt k init rest fallback a u)) := by
      refine beginCall (.conjLeft old) (.conjRight old) data ?_
      intro i v g reg
      exact (route i v g reg).eqTrans (replyEq k i v g reg _ _ _ _ _ _ _ _)
    exact transport (equation k init rest fallback a j u)
      (ApplyNumber.finish sent (leftField (leftField (Proof.refl _))) no)

def recognized (hit : Proof Δ (ruleAt rule Replace.scanner u)) :
    Proof Δ (enabledAt (Menu.gate (handler k init rest scanner).key) u) :=
  (Menu.gateEq _ _).eqTrans ((detect _ _).give hit)

end Common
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
