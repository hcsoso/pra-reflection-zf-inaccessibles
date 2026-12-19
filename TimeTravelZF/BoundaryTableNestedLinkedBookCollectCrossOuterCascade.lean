import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterBound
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
def terminal (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (a j t : Term n) :=
  loop (clashGate scanner) (ServiceLoop.runCode k init rest fallback) a j t j

def cascade (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (a table j t : Term n) :=
  let u := terminal k init rest fallback scanner a j t
  Formula.imp (atBranch k init rest fallback scanner a table t)
    (.imp (missed k init rest fallback a j)
      (.conj (atBranch k init rest fallback scanner a table u)
        (.conj (Internal.lower (fst u) (fst t)) (clashAt scanner u).neg)))

def cascadeProof (a table j t : Term n) :
    Proof Δ (cascade k init rest fallback scanner a table j t) := by
  let P := atBranch k init rest fallback scanner a table t
  let Q := missed k init rest fallback a j
  let u := terminal k init rest fallback scanner a j t
  have done : Proof (Q :: P :: Δ) (result k init rest fallback scanner (clashGate scanner)
      (ServiceLoop.runCode k init rest fallback) a table j t) :=
    reduce (clashSteps _ _ _ _ _) (.logical (.premise (.succ .zero))) (.logical (.premise .zero))
  have data := Proof.conjRight done
  exact .impIntro (.impIntro (.conjIntro (.conjLeft done) (.conjIntro (.conjLeft data)
    (.impIntro (.impElim (PRA.under (clashAt scanner u) (.conjRight data))
      ((recognize scanner u).give (.logical (.premise .zero))))))))

def cascadeInPRA (k : Nat) (init : Program 1) (rest fallback scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (cascade k init rest fallback scanner (.var 3) (.var 2) (.var 1) (.var 0)))))) := by
  repeat apply Proof.allIntro
  exact cascadeProof _ _ _ _

/-- The remaining rule proofs can use a single non-clash dispatcher.
The requested length is the second argument of both programs. -/
def OtherSteps (k : Nat) (init : Program 1) (rest fallback scanner step₀ : Program 3) :=
  ∀ {m : Nat} {Γ : List (Formula m)} {a table j t : Term m},
    Proof Γ (atBranch k init rest fallback scanner a table t) →
    Proof Γ (missed k init rest fallback a j) →
    Proof Γ (clashAt scanner t).neg →
    Proof Γ (advanced k init rest fallback scanner a table t (.ternary step₀ a j t))

def combined (k : Nat) (init : Program 1) (rest fallback scanner step₀ : Program 3) : Program 3 :=
  Program.ifOne ((clashGate scanner).apply₁ (.proj 2)) (ServiceLoop.runCode k init rest fallback) step₀

def transport (eq : Proof Δ (.eq u v))
    (ok : Proof Δ (advanced k init rest fallback scanner a table t v)) :
    Proof Δ (advanced k init rest fallback scanner a table t u) :=
  .conjIntro (shift eq.symmEq (.conjLeft ok))
    (replaceBound (mapOne .leftCode eq).symmEq (.refl _) (.conjRight ok))

def always : Program 1 := constNat 1 1

def combine (otherSteps : OtherSteps k init rest fallback scanner step₀) :
    Steps k init rest fallback scanner always (combined k init rest fallback scanner step₀) := by
  intro m Γ a table j t old no _
  let σ := Generate.triple a j t
  let gate := (clashGate scanner).apply₁ (.proj 2 : Program 3)
  let P := clashAt scanner t
  have eq : Proof Γ (.eq (.app gate σ) (.unary (clashGate scanner) t)) :=
    unaryComp _ _ σ (.equation (.proj 2 σ))
  refine TreeScan.Orient.split P ?_ ?_
  · have hit : Proof (P :: Γ) (enabledAt (clashGate scanner) t) := (recognize scanner t).give (.logical (.premise .zero))
    exact transport (TreeScan.Orient.selectYes ((PRA.under P eq).eqTrans hit) (.refl _))
      (clashSteps k init rest fallback scanner (PRA.under P old) (PRA.under P no) hit)
  · have miss : Proof (P.neg :: Γ) P.neg := .logical (.premise .zero)
    have skip : Proof (P.neg :: Γ) (Formula.eq (.app gate σ) .one).neg :=
      .impIntro (.impElim (PRA.under _ miss) ((recognize scanner t).take
        ((PRA.under _ (PRA.under P.neg eq.symmEq)).eqTrans assumeEq)))
    exact transport (TreeScan.Orient.selectNo skip (.refl _))
      (otherSteps (PRA.under P.neg old) (PRA.under P.neg no) miss)

def prefixProof (otherSteps : OtherSteps k init rest fallback scanner step₀)
    (old : Proof Δ (atBranch k init rest fallback scanner a table t)) (j : Term n) :
    Proof Δ (Answer.Queue.legal k init rest fallback a j) := by
  let P := missed k init rest fallback a j
  let u := loop always (combined k init rest fallback scanner step₀) a j t j
  have final := reduce (combine otherSteps) (PRA.under P old) (show Proof (P :: Δ) P from .logical (.premise .zero))
  have hit : Proof (P :: Δ) (enabledAt always u) := numeralEquation (Fin.cases u Fin.elim0) 1
  exact .impElim (.peirce (B := .falsum)) (.impIntro (.absurd (.impElim (.conjRight (.conjRight final)) hit)))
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
