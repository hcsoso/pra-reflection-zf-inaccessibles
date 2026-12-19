import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterGapFacts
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

inductive Op where
  | split (a : Aux.Num)
  | make (a b : Aux.Num)
  | read (a b : Aux.Num)
  deriving DecidableEq

namespace Op
def tree : Op → Aux.Tree
  | .split a => .predCases a
  | .make a b => .makeGap a b
  | .read a b => .readGap a b

def input (w : Term n) : Op → Term n
  | .split a => Truth.value w a
  | _ => .zero

def branch (op : Op) (w : Term n) (yes : Bool) :=
  if yes then Formula.eq (input w op) .zero else nonzeroTerm (input w op)

def gapPair (a b : Aux.Num) : Term n :=
  pair (joinCode 3 (.unary liftNumber (val (num a))) Calc.nextVar0) (.unary liftNumber (val (num b)))

def predPair (a : Aux.Num) : Term n := pair (.unary liftNumber (val (num a))) Calc.nextVar0

def offered : Op → Bool → Term n
  | .split a,true => Calc.zeroTest (val (num a))
  | .split a,false => tagTerm 11 (tagTerm 6 (predPair a))
  | .make a b,_ => tagTerm 11 (tagTerm 6 (gapPair a b))
  | .read a b,_ => joinCode 7 (val (num a)) (val (num b))

def answer (w : Term n) : Op → Bool → Term n
  | .split a,false => Calc.witness (Calc.predValue w (val (num a)))
  | .make a b,_ => Calc.witness (Calc.difference w (val (num a)) (val (num b)))
  | _,_ => Calc.unit

def cert (w : Term n) : Op → Bool → Term n
  | .split a,false => Calc.tree w (predPair a) (Calc.predValue w (val (num a)))
  | .make a b,_ => Calc.tree w (gapPair a b) (Calc.difference w (val (num a)) (val (num b)))
  | op,yes => Depth.atom w (offered op yes) Calc.unit

def test (op : Op) (Γ : Aux.Ctx) (x ctx : Term n) :=
  Formula.conj (.eq x (val (addr op.tree Γ))) (.eq ctx (val (Library.Encode.env Γ)))

def encodedPred (a : Aux.Num) :
    Proof Δ (.eq (val (form (.numEq (Aux.subTerm Aux.nextVar a) (.succ (.var 0)))))
      (tagTerm 6 (predPair a))) :=
  Library.Encode.tag 6 (Library.Encode.join (Shift.quoted a).symmEq
    (Library.Encode.tag 2 (Library.Encode.tag 0 Library.Encode.zero)))

def encodedGap (a b : Aux.Num) :
    Proof Δ (.eq (val (form (Aux.gap a b))) (tagTerm 11 (tagTerm 6 (gapPair a b)))) :=
  Library.Encode.tag 11 (Library.Encode.tag 6 (Library.Encode.join
    (Library.Encode.tag 3 (Library.Encode.join (Shift.quoted a).symmEq
      (Library.Encode.tag 2 (Library.Encode.tag 0 Library.Encode.zero))))
    (Shift.quoted b).symmEq))

variable {op : Op} {o m : Nat} {yes : Bool}

def denies (ok : op.tree.check o m Γ = true)
    (eq : Proof Δ (.eq (val (Library.Encode.env Γ)) ctx)) (yes : Bool) :
    Proof Δ (mem ctx (Exit.neg (offered op yes))) := by
  cases op <;> simp only [tree,Aux.Tree.check,Bool.and_eq_true,Aux.containsAt_iff] at ok
  case split a =>
    cases yes
    · exact Links.memberBridge (Library.Encode.presentAt eq ok.2
        (Library.Encode.tag 8 (Library.Encode.tag 11 (encodedPred a))))
    · exact Links.memberBridge (Library.Encode.presentAt eq ok.1.2
        (Library.Encode.tag 8 (Library.Encode.tag 6 (Library.Encode.join (ident _)
          (Library.Encode.tag 1 Library.Encode.zero)))))
  case make a b =>
    exact Links.memberBridge (Library.Encode.presentAt eq ok.2 (Library.Encode.tag 8 (encodedGap a b)))
  case read a b =>
    exact Links.memberBridge (Library.Encode.presentAt eq ok.2
      (Library.Encode.tag 8 (Library.Encode.tag 7 (Library.Encode.join (ident _) (ident _)))))

def supply (ok : op.tree.check o m Γ = true)
    (eq : Proof Δ (.eq (val (Library.Encode.env Γ)) ctx))
    (choice : Proof Δ (branch op w yes))
    (state : Proof Δ (Synthesis.ready k N table p b log bound w ctx xs cs labels)) :
    Proof Δ (Synthesis.ready k N table p b log bound w (TreeScan.push (offered op yes) ctx)
      (TreeScan.push (answer w op yes) xs) (TreeScan.push (cert w op yes) cs) labels) := by
  cases op <;> simp only [tree,Aux.Tree.check,Bool.and_eq_true,Aux.containsAt_iff] at ok
  case split a =>
    cases yes
    · exact addWitness state (Deep.equalityTree (encodedPred a) (Truth.predCase (a := a) choice))
    · exact addFact (j := 6) (by decide) (by decide) (by decide) state (Truth.sendZero (a := a) choice)
  case make a b =>
    have fact := Truth.less (Truth.comparison (truth state) eq ok.1.2)
    exact addWitness state (Deep.equalityTree (Library.Encode.tag 6 (Library.Encode.join
      (Library.Encode.tag 3 (Library.Encode.join (Shift.quoted a).symmEq
        (Library.Encode.tag 2 (Library.Encode.tag 0 Library.Encode.zero))))
      (Shift.quoted b).symmEq)) (Truth.makeGap fact))
  case read a b =>
    exact addFact (j := 7) (by decide) (by decide) (by decide) state (Truth.ofAtom (by decide)
      (Library.Encode.tag 7 (Library.Encode.join (ident _) (ident _)))
      (Truth.fromGap (truth state) eq ok.1.2))

def mobile (op : Op) (yes : Bool) (old : Proof Δ (Vault.checked k labels tape s w ctx xs cs)) :
    Proof Δ (Vault.checked k labels tape s w (TreeScan.push (offered op yes) ctx)
      (TreeScan.push (answer w op yes) xs) (TreeScan.push (cert w op yes) cs)) := by
  cases op <;> cases yes <;> first
    | exact protectWitness old
    | exact ArithmeticLeaf.protect (j := 6) (by decide) (by decide) old
    | exact ArithmeticLeaf.protect (j := 7) (by decide) (by decide) old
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
