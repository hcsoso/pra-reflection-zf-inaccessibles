import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedItem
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
open Aux.Boundary (localRoofs localCollect hypothesis)
open Aux.F (prec conj bank)
def level := Aux.Boundary.node (localCollect 0)

/-- At the permanent point j the lower chain, if present, begins
at j-1. The bank insertion point is shared by every level. -/
structure Parts (n : Nat) where
  ceiling : Item n
  insertion : Item n
  low : Item n
  roofs : Item n
  collection : Item n
  previous : Item n

def extend (y : Term n) (j : Nat) := Env.extended false y (.numeral j)

def bankItem (k : Nat) (y : Term n) (d : Parts n) :=
  Item.packAt y (.numeral (k+2)) (conj (prec 0 1) (bank 0))
    (Item.bothAt (extend y (k+2)) (prec 0 1) (bank 0) d.low d.insertion)

def levelItem (k : Nat) (y : Term n) (d : Parts n) :=
  Item.bothAt y (Aux.F.roof 0) (conj Aux.Boundary.bankBelow (conj (localRoofs 0) (localCollect 0))) d.ceiling
    (Item.bothAt y Aux.Boundary.bankBelow (conj (localRoofs 0) (localCollect 0)) (bankItem k y d)
      (Item.bothAt y (localRoofs 0) (localCollect 0) d.roofs d.collection))

def atLevel (k : Nat) (N table p b log labels tape y : Term n) (d : Parts n) :=
  let test := ok k N table p b log labels tape
  let u := extend y (k+2)
  let I := Term.numeral (n := n) (k+2)
  Formula.conj (Travel.Agreement.agrees (snapshot k p b) I I)
    (.conj (test y (Aux.F.roof 0) d.ceiling)
    (.conj (test u (prec 0 1) d.low)
    (.conj (test u (bank 0) d.insertion)
    (.conj (test y (localRoofs 0) d.roofs) (test y (localCollect 0) d.collection)))))

def certifyLevel {d₀ : Parts n} (h : Proof Δ (atLevel k N table p b log labels tape y d₀)) :
    Proof Δ (ok k N table p b log labels tape y level (levelItem k y d₀)) := by
  have top := Proof.conjRight h
  have edge := Proof.conjRight top
  have ins := Proof.conjRight edge
  have denials := Proof.conjRight ins
  exact andIntro (.conjLeft top) (andIntro
    (exIntro (.conjLeft h) (andIntro (.conjLeft edge) (.conjLeft ins)))
    (andIntro (.conjLeft denials) (.conjRight denials)))

def chainItem (k : Nat) (d : Nat → Parts n) : Nat → Term n → Item n
  | 0,y => levelItem k y (d 0)
  | j+1,y =>
    let z := extend y j
    let child := Aux.Boundary.tower (localCollect 0) j
    let link := conj (prec 0 1) child
    Item.bothAt y level (.ex link) (levelItem k y (d (j+1)))
      (Item.packAt y (.numeral j) link
        (Item.bothAt z (prec 0 1) child (d (j+1)).previous (chainItem k d j z)))

def chainChecks (k : Nat) (N table p b log labels tape : Term n) (d : Nat → Parts n) :
    Nat → Term n → Formula n
  | 0,y => atLevel k N table p b log labels tape y (d 0)
  | j+1,y =>
    let z := extend y j
    let v := Term.numeral (n := n) j
    Formula.conj (atLevel k N table p b log labels tape y (d (j+1)))
      (.conj (Travel.Agreement.agrees (snapshot k p b) v v)
      (.conj (ok k N table p b log labels tape z (prec 0 1) (d (j+1)).previous)
        (chainChecks k N table p b log labels tape d j z)))

def certifyChain {d₀ : Nat → Parts n} {j₀ : Nat}
    (h : Proof Δ (chainChecks k N table p b log labels tape d₀ j₀ y)) :
    Proof Δ (ok k N table p b log labels tape y (Aux.Boundary.tower (localCollect 0) j₀) (chainItem k d₀ j₀ y)) := by
  induction j₀ generalizing y with
  | zero => exact certifyLevel h
  | succ j ih =>
    have next := Proof.conjRight h
    have link := Proof.conjRight next
    exact andIntro (certifyLevel (.conjLeft h))
      (exIntro (.conjLeft next) (andIntro (.conjLeft link) (ih (.conjRight link))))

def rootItem (j : Nat) (d : Nat → Parts n) :=
  Item.packAt Reindex.emptyFrame (.numeral j) (Aux.Boundary.tower (localCollect 0) j)
    (chainItem (j+1) d j (extend Reindex.emptyFrame j))

def rootChecks (j : Nat) (N table p b log labels tape : Term n) (d : Nat → Parts n) :=
  let v := Term.numeral (n := n) j
  Formula.conj (Travel.Agreement.agrees (snapshot (j+1) p b) v v)
    (chainChecks (j+1) N table p b log labels tape d j (extend Reindex.emptyFrame j))

def certifyRoot {d₀ : Nat → Parts n} {j₀ : Nat}
    (h : Proof Δ (rootChecks j₀ N table p b log labels tape d₀)) :
    Proof Δ (ok (j₀+1) N table p b log labels tape Reindex.emptyFrame
      (hypothesis j₀) (rootItem j₀ d₀)) :=
  exIntro (.conjLeft h) (certifyChain (.conjRight h))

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
