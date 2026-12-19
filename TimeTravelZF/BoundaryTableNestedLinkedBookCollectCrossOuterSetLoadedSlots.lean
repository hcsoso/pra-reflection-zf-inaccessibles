import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedAtoms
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
open Aux.Boundary (localRoofs localCollect)

/-- Before level i is introduced, the frame contains precisely the
levels above i, in reverse order of introduction. -/
def older : Nat → Term n → Nat → Term n
  | 0,y,_ => y
  | j+1,y,i => if i ≤ j then older j (extend y (j+1)) i else y

theorem olderSelf (j : Nat) (y : Term n) : older j y j = y := by
  cases j with
  | zero => rfl
  | succ j => simp only [older,Nat.not_succ_le_self,ite_false]

structure Responses (n : Nat) where
  roofs : Item n
  collection : Item n

def fill (k i : Nat) (y : Term n) (r : Responses n) : Parts n :=
  let w := extend y i
  let z := extend w (k+2)
  ⟨roofItem w,bankLeaf z,edgeItem z,r.roofs,r.collection,edgeItem (extend w i.pred)⟩

def geometric (k : Nat) (labels s : Term n) (j : Nat) :=
  let I := Term.numeral (n := n) (k+2)
  let t := Term.numeral (n := n) j
  Formula.conj (Travel.Agreement.agrees s I I)
    (.conj (Facts.supply labels s I)
    (.conj (Travel.Agreement.agrees s t t)
    (.conj (Facts.ceiling s t) (boundedEdge s I t))))

def callbacks (k : Nat) (N table p b log labels tape y : Term n) (r : Responses n) :=
  Formula.conj (ok k N table p b log labels tape y (localRoofs 0) r.roofs)
    (ok k N table p b log labels tape y (localCollect 0) r.collection)

def fillLevel {j₀ : Nat} {r₀ : Responses n}
    (geom : Proof Δ (geometric k labels (snapshot k p b) j₀))
    (calls : Proof Δ (callbacks k N table p b log labels tape (extend y j₀) r₀)) :
    Proof Δ (atLevel k N table p b log labels tape (extend y j₀) (fill k j₀ y r₀)) := by
  have bank := Proof.conjRight geom
  have facts := Proof.conjRight (Proof.conjRight bank)
  exact .conjIntro (.conjLeft geom) (.conjIntro (roofOk (.conjLeft facts))
    (.conjIntro (edgeOk (.conjRight facts)) (.conjIntro (bankOk (.conjLeft bank)) calls)))

variable {j₀ : Nat} {d₀ : Nat → Parts n} {r₀ : Nat → Responses n}

def geometryChain
    (align : ∀ i ≤ j₀, d₀ i = fill k i (older j₀ y i) (r₀ i))
    (geom : ∀ i ≤ j₀, Proof Δ (geometric k labels (snapshot k p b) i))
    (adjacent : ∀ i < j₀, Proof Δ (boundedEdge (snapshot k p b) (.numeral i) (.numeral (i+1))))
    (calls : ∀ i ≤ j₀, Proof Δ (callbacks k N table p b log labels tape
      (extend (older j₀ y i) i) (r₀ i))) :
    Proof Δ (chainChecks k N table p b log labels tape d₀ j₀ (extend y j₀)) := by
  induction j₀ generalizing y with
  | zero =>
    rw [chainChecks,align 0 (Nat.le_refl _)]
    exact fillLevel (geom 0 (Nat.le_refl _)) (calls 0 (Nat.le_refl _))
  | succ j ih =>
    have lower (i : Nat) (hi : i ≤ j) :
        older (j+1) y i = older j (extend y (j+1)) i := by rw [older,ite_eq_left hi]
    have c := calls (j+1) (Nat.le_refl _)
    rw [olderSelf] at c
    rw [chainChecks,align (j+1) (Nat.le_refl _),olderSelf]
    refine .conjIntro (fillLevel (geom _ (Nat.le_refl _)) c)
      (.conjIntro (.conjLeft (.conjRight (.conjRight (geom j (by omega)))))
      (.conjIntro (edgeOk (adjacent j (by omega))) ?_))
    refine ih ?_ (fun i hi => geom i (by omega)) (fun i hi => adjacent i (by omega)) ?_
    · intro i hi
      rw [align i (by omega),lower i hi]
    · intro i hi
      rw [← lower i hi]
      exact calls i (by omega)

def geometryRoot
    (align : ∀ i ≤ j₀, d₀ i = fill (j₀+1) i (older j₀ Reindex.emptyFrame i) (r₀ i))
    (geom : ∀ i ≤ j₀, Proof Δ (geometric (j₀+1) labels (snapshot (j₀+1) p b) i))
    (adjacent : ∀ i < j₀, Proof Δ (boundedEdge (snapshot (j₀+1) p b) (.numeral i) (.numeral (i+1))))
    (calls : ∀ i ≤ j₀, Proof Δ (callbacks (j₀+1) N table p b log labels tape
      (extend (older j₀ Reindex.emptyFrame i) i) (r₀ i))) :
    Proof Δ (rootChecks j₀ N table p b log labels tape d₀) :=
  .conjIntro (.conjLeft (.conjRight (.conjRight (geom _ (Nat.le_refl _)))))
    (geometryChain align geom adjacent calls)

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
