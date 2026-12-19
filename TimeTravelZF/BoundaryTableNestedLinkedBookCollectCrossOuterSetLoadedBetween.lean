import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedTwo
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
namespace SetBirth
open Answer.Queue (decision)
open Branch (atBranch)
open Ledger
open Travel (snoc)
variable {next : Term n}

open Numeric
open Forward (tickets)
open Theory.Compile.TowerReplay (rules)

namespace Loaded
namespace Permit
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair
set_option maxHeartbeats 900000
set_option pp.maxSteps 220

open Ledger.Facts (pt)
open Aux.Boundary (higher)
open Path.Retain

def topAt (P : Term n) (out : Proof Δ (.eq B (afterBirth k N p b c (roofLabel k b j)))) :
    Proof Δ (Facts.ceiling (snapshot k P B) (width k b)) := by
  have hit := Permanent.born (Δ := Δ) k N p b c j .one
    (.binary (Machine.upperEdges k) b j)
  have loc : Proof Δ (Return.ordinary k B (width k b)
      (Permanent.record N p (width k b) j .one)) :=
    (mapTwo (Machine.ordinary k) out (.refl _)).eqTrans hit
  have hx := Paste.boundOf loc
  have pt := (Projection.pointOf (Prefix.Check.dotsEq (Supply.archive k P) k B) hx).eqTrans
    (Projection.hasDot loc)
  exact .conjIntro (replaceBound (Prefix.Check.countEq (Supply.archive k P) k B).symmEq (.refl _) hx)
    ((mapOne .leftCode pt).eqTrans ((mapOne .leftCode (pairFields.right _ _)).eqTrans
      (pairFields.left _ _)))


def position (k : Nat) (p b x y j : Term n) :=
  let s := snapshot k p b
  Formula.conj (Travel.Agreement.agrees s y y)
    (.conj (Facts.ceiling s y) (.conj (boundedEdge s y j) (boundedEdge s x y)))

def bounds (p : Term n) (ordered : Proof Δ (Region.board k b))
    (e : Proof Δ (mem (down b) (pair x y))) :
    Proof Δ (boundedEdge (snapshot k p b) x y) := by
  have ok := Region.read ordered e
  exact Prefix.Check.edge _ (.conjLeft ok) (.conjLeft (.conjRight ok)) e

def locate (out : Proof Δ (effect k policy a i x t)) :
    let g := SourceBudget.input k a
    let src := Batch.Mixed.now k policy g i
    let dst := Batch.Mixed.now k policy g (.unary .succ i)
    Proof Δ (position k dst.log dst.board x (width k src.board) (index t)) := by
  let g := SourceBudget.input k a
  let src := Batch.Mixed.now k policy g i
  let dst := Batch.Mixed.now k policy g (.unary .succ i)
  have step := Proof.conjLeft out
  have ordered := Zone.ordered (Proof.conjLeft step)
  have diag := MixedDiagonal.reached (Proof.conjLeft step)
  have board := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight step)))
  have top := topAt (k := k) (j := index t) (N := (header g).budget) (p := src.log)
    (b := debit src.board) (c := Series.flag 0) dst.log board
  have e := Frame.debitWidth (Δ := Δ) k src.board
  have ceil : Proof Δ (Facts.ceiling (snapshot k dst.log dst.board) (width k src.board)) :=
    .conjIntro (replaceBound (.refl _) (mapOne .succ e) (.conjLeft top))
      ((Proof.conjLeft (Ledger.reflex _ e)).symmEq.eqTrans (Proof.conjRight top))
  have edges := Proof.conjRight (Proof.conjRight out)
  exact .conjIntro (Depth.Color.Checked.read diag (.conjLeft ceil)) (.conjIntro ceil
    (.conjIntro (bounds _ ordered (.conjRight edges)) (bounds _ ordered (.conjLeft edges))))

def orderAtom (w : Term n) (l₀ r₀ : Nat) :=
  atomic w (joinCode 2 (.numeral l₀) (.numeral r₀)) Cert.Vault.pathArg

def orderOk (l₀ r₀ : Nat) (L₀ : Proof Δ (.eq (pt w (.numeral l₀)) x))
    (R₀ : Proof Δ (.eq (pt w (.numeral r₀)) y))
    (h : Proof Δ (boundedEdge (snapshot k p b) x y)) :
    Proof Δ (ok k N table p b log labels tape w (.prec l₀ r₀) (orderAtom w l₀ r₀)) :=
  atomicOk (j := 2) (by decide) (by decide) (GraphLeaf.Step.encoded l₀ r₀)
    (Ledger.Physical.leaf (by decide) (Ledger.Physical.order (Paste.reindex L₀.symmEq R₀.symmEq h)))
    (TreeCheck.leaf (by decide) (TreeCheck.other (by decide) (by decide) (by decide) (by decide) (by decide)))

def proofOfRoof (v y : Term n) :=
  let w := Env.extended false v y
  let pair₀ := Item.bothAt w (.roof 0) (.prec 1 0) (roofItem w) (orderAtom w 1 0)
  let all₀ := Item.bothAt w (.prec 0 2) (.conj (.roof 0) (.prec 1 0)) (orderAtom w 0 2) pair₀
  Item.packAt v y (.conj (.prec 0 2) (.conj (.roof 0) (.prec 1 0))) all₀

def certify (h : Proof Δ (position k p b x y j))
    (bound₀ : Proof Δ (.eq (pt w .zero) j)) :
    let v := Env.extended false w x
    Proof Δ (ok k N table p b log labels tape v (higher 0 1) (proofOfRoof v y)) := by
  let v := Env.extended false w x
  let z := Env.extended false v y
  have Y₀ := SetReply.firstPoint (Δ := Δ) v y
  have X₀ := (SetReply.shiftPoint (Δ := Δ) v y .zero).eqTrans (SetReply.firstPoint _ _)
  have J₀ := (SetReply.shiftPoint (Δ := Δ) v y .one).eqTrans
    ((SetReply.shiftPoint w x .zero).eqTrans bound₀)
  have geom := Proof.conjRight h
  have edges := Proof.conjRight geom
  exact exIntro (.conjLeft h) (andIntro (orderOk 0 2 Y₀ J₀ (.conjLeft edges))
    (andIntro (roofOk (.conjLeft geom)) (orderOk 1 0 X₀ Y₀ (.conjRight edges))))

end Permit
end Loaded
end SetBirth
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
