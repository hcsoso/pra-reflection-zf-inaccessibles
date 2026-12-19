import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedTree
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
open TreeScan.ClosedUse (form)
variable {A₀ B₀ : Aux.F}

structure Item (n : Nat) where
  value : Term n
  cert : Term n

def ok (k : Nat) (N table p b log labels tape y : Term n) (A : Aux.F) (r : Item n) :=
  valid k N table p b log labels tape y (form A) r.value r.cert

def Item.bothAt (y : Term n) (A B : Aux.F) (r q : Item n) : Item n :=
  ⟨evidencePair r.value q.value, pairTree y (form A) (form B) r.value q.value r.cert q.cert⟩

def Item.packAt (y t : Term n) (A : Aux.F) (r : Item n) : Item n :=
  ⟨tagTerm 3 (pair t r.value), objectTree y t (form A) r.value r.cert⟩

def joinEq (A B : Aux.F) :
    Proof Δ (.eq (form (.conj A B)) (joinCode 9 (form A) (form B))) := by
  let σ : Fin 2 → Term n := Fin.cases .zero (Fin.cases .zero Fin.elim0)
  exact fixedEq 9 (xs := σ) (binaryComp .pairCode (Source.Quote.form A) (Source.Quote.form B)
    σ (.refl _) (.refl _))

def existsEq (A : Aux.F) :
    Proof Δ (.eq (form (.ex A)) (tagTerm 10 (form A))) :=
  fixedEq 10 (p := Source.Quote.form A)
    (xs := Fin.cases .zero (Fin.cases .zero Fin.elim0)) (.refl _)

variable {r₀ q₀ : Item n}

def andIntro (l : Proof Δ (ok k N table p b log labels tape y A₀ r₀))
    (r : Proof Δ (ok k N table p b log labels tape y B₀ q₀)) :
    Proof Δ (ok k N table p b log labels tape y (.conj A₀ B₀) (Item.bothAt y A₀ B₀ r₀ q₀)) :=
  rename (joinEq A₀ B₀).symmEq (both l r)

def exIntro (self : Proof Δ (Travel.Agreement.agrees (snapshot k p b) t t))
    (child : Proof Δ (ok k N table p b log labels tape (Env.extended false y t) A₀ r₀)) :
    Proof Δ (ok k N table p b log labels tape y (.ex A₀) (Item.packAt y t A₀ r₀)) :=
  rename (existsEq A₀).symmEq (witness self child)

/-- All three groups of row checks are populated from the same item. -/
def singleton (h : Proof Δ (ok k N table p b log labels tape y A₀ r₀)) :
    let s := snapshot k p b
    let ctx := TreeScan.push (form A₀) .zero
    let xs := TreeScan.push r₀.value .zero
    let cs := TreeScan.push r₀.cert .zero
    Proof Δ (.conj (Shelf.valid k N table p b log (size log) y ctx xs cs)
      (.conj (Tail.checks labels s ctx xs cs)
      (.conj (Deep.aligned ctx xs cs) (Vault.checked k labels tape s y ctx xs cs)))) := by
  have rest := Proof.conjRight h
  have guards := Proof.conjLeft rest
  have checks := Proof.conjRight rest
  have tests := Proof.conjRight checks
  have empty : Proof Δ (Vault.checked k labels tape (snapshot k p b) y .zero .zero .zero) :=
    .conjIntro (Inputs.initial _ _)
      (.conjIntro (Left.ReserveCheck.empty _ _) (Check.empty _ _ _))
  exact .conjIntro (Shelf.insert (Shelf.empty _ _ _ _ _ _ _ _) (.conjLeft h))
    (.conjIntro (.conjIntro
      (Ledger.Physical.add (Ledger.Physical.empty _) (.conjLeft (.conjLeft guards)))
      (TreeCheck.add (TreeCheck.empty _ _) (.conjRight (.conjLeft guards))))
    (.conjIntro (Deep.add (.conjRight ArithmeticReturn.seed) (.conjRight guards))
      (Vault.includeHead empty (.conjLeft checks) (.conjLeft tests) (.conjRight tests))))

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
