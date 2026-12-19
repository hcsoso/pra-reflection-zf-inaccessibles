import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterPriority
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
namespace Handler
variable {test : Program 3}

def restrictionHandler (rule : Restricts test) : Handler k init rest fallback scanner :=
  ⟨ruleGate test scanner, reduceCode, narrowSteps rule k init rest fallback scanner⟩

def pairs : Handler k init rest fallback scanner :=
  ⟨ruleGate unpackRule scanner, unpackCode, unpackSteps k init rest fallback scanner⟩

def clashes : Handler k init rest fallback scanner :=
  ⟨clashGate scanner, ServiceLoop.runCode k init rest fallback, clashSteps k init rest fallback scanner⟩

def base : Handler k init rest fallback scanner :=
  first clashes (first pairs (first (restrictionHandler (test := Single.rule) single)
    (restrictionHandler (test := TreeScan.Fresh.keepRule) fresh)))

def family : Nat → Handler k init rest fallback scanner
  | 0 => base
  | d+1 => first (restrictionHandler (test := Keep.rule (d+1)) (keep (d+1))) (family d)

def absent (scanner : Program 3) (u : Term n) :=
  Formula.conj (clashAt scanner u).neg
    (.conj (ruleAt unpackRule scanner u).neg
      (.conj (ruleAt Single.rule scanner u).neg (ruleAt TreeScan.Fresh.keepRule scanner u).neg))

def excludes (test scanner : Program 3) (no : Proof Δ (enabledAt (ruleGate test scanner) u).neg) :
    Proof Δ (ruleAt test scanner u).neg :=
  .impIntro (.impElim (PRA.under _ no) ((detect test scanner u).give (.logical (.premise .zero))))

variable (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
local notation "handlers" => family (k := k) (init := init) (rest := rest) (fallback := fallback) (scanner := scanner)

def noBase (d : Nat) (no : Proof Δ (enabledAt (handlers d).gate u).neg) :
    Proof Δ (absent scanner u) := by
  induction d with
  | zero =>
    have p := remaining _ _ no
    have q := remaining _ _ (Proof.conjRight p)
    have r := remaining _ _ (Proof.conjRight q)
    exact .conjIntro (.impIntro (.impElim (PRA.under _ (.conjLeft p))
      ((recognize scanner u).give (.logical (.premise .zero)))))
      (.conjIntro (excludes unpackRule scanner (.conjLeft q))
        (.conjIntro (excludes Single.rule scanner (.conjLeft r))
          (excludes TreeScan.Fresh.keepRule scanner (.conjRight r))))
  | succ d ih => exact ih (.conjRight (remaining _ _ no))

def noKeep (d m : Nat) (lo : 0 < m) (hi : m ≤ d)
    (no : Proof Δ (enabledAt (handlers d).gate u).neg) :
    Proof Δ (ruleAt (Keep.rule m) scanner u).neg := by
  induction d with
  | zero => exact False.elim (Nat.not_lt_of_ge hi lo)
  | succ d ih =>
    have p := remaining _ _ no
    by_cases e : m = d+1
    · subst m
      exact excludes _ scanner (.conjLeft p)
    · exact ih (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hi e)) (.conjRight p)

def residual (d : Nat) (a table j t : Term n) :=
  let h := handlers d
  let u := h.run a j t
  Formula.imp (atBranch k init rest fallback scanner a table t)
    (.imp (missed k init rest fallback a j)
      (.conj (atBranch k init rest fallback scanner a table u)
        (.conj (Internal.lower (fst u) (fst t))
          (.conj (absent scanner u) (enabledAt h.gate u).neg))))

def residualProof (d : Nat) (a table j t : Term n) :
    Proof Δ (residual k init rest fallback scanner d a table j t) := by
  let P := atBranch k init rest fallback scanner a table t
  let Q := missed k init rest fallback a j
  have old : Proof (Q :: P :: Δ) P := .logical (.premise (.succ .zero))
  have no : Proof (Q :: P :: Δ) Q := .logical (.premise .zero)
  have done := (handlers d).finish old no
  have tail := Proof.conjRight done
  exact .impIntro (.impIntro (.conjIntro (.conjLeft done) (.conjIntro (.conjLeft tail)
    (.conjIntro (noBase k init rest fallback scanner d (.conjRight tail)) (.conjRight tail)))))

def residualInPRA (d : Nat) :
    Proof (n := 0) [] (.all (.all (.all (.all (residual k init rest fallback scanner d (.var 3) (.var 2) (.var 1) (.var 0)))))) := by
  repeat apply Proof.allIntro
  exact residualProof k init rest fallback scanner d _ _ _ _

def excludeLaw (d m : Nat) (a table j t : Term n) :=
  let u := (handlers d).run a j t
  Formula.imp (atBranch k init rest fallback scanner a table t)
    (.imp (missed k init rest fallback a j) (ruleAt (Keep.rule m) scanner u).neg)

def excludeInPRA (d m : Nat) (lo : 0 < m) (hi : m ≤ d) :
    Proof (n := 0) [] (.all (.all (.all (.all (excludeLaw k init rest fallback scanner d m (.var 3) (.var 2) (.var 1) (.var 0)))))) := by
  repeat apply Proof.allIntro
  let P := atBranch k init rest fallback scanner (.var 3) (.var 2) (.var 0) (n := 4)
  let Q := missed k init rest fallback (.var 3) (.var 1) (n := 4)
  have old : Proof [Q,P] P := .logical (.premise (.succ .zero))
  have no : Proof [Q,P] Q := .logical (.premise .zero)
  have done := (handlers d).finish old no
  exact .impIntro (.impIntro (noKeep k init rest fallback scanner d m lo hi
    (.conjRight (.conjRight done))))

end Handler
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
