import TimeTravelZF.BoundaryTableNestedInsertInterval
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

open ProofTree (inactive)
open Ledger.TriggerDraw (atom)
open Support.Check.Origin (leftHole rightHole)

def verified (k : Nat) (N table p b log w f x c : Term n) :=
  Formula.conj (archived k N table p b log (size log) w f x c)
    (Ledger.Physical.ok (snapshot k p b) c)

def order (N table log : Term n) (edge : Proof Δ (boundedEdge (snapshot k p b) (pt w i) (pt w j))) :
    Proof Δ (verified k N table p b log w (joinCode 2 i j) TriggerDraw.atom
      (Depth.atom w (joinCode 2 i j) TriggerDraw.atom)) :=
  .conjIntro (Parametric.make (.conjIntro (Nested.positive (by decide))
    (.conjIntro (inactive (by decide)) (.conjIntro (inactive (by decide)) (inactive (by decide))))))
    (Ledger.Physical.leaf (by decide) (Ledger.Physical.order edge))

def denial (ok : Proof Δ (archived k N table p b log bound y (Exit.neg f) x c)) :
    Proof Δ (Ledger.Physical.ok (snapshot k p b) c) := by
  have eq := Proof.conjLeft ok
  refine (mapTwo (paramCourse Ledger.Physical.step) eq (.refl _)).eqTrans ?_
  exact Ledger.Physical.make _ _ (.conjIntro (Ledger.Physical.other (by decide) (by decide) (by decide))
    (.conjIntro (inactive (by decide)) (.conjIntro (inactive (by decide)) (inactive (by decide)))))

def core (ok : Proof Δ (archived k N table p b log (size log) w (inner c) x z)) :
    Proof Δ (verified k N table p b log w (inner c) x z) := by
  have kids := Proof.conjRight (Parametric.split ok)
  have l := denial (Parametric.relabel (.refl _) (pairFields.left _ _) (.refl _) (Proof.conjLeft kids))
  have r := denial (Parametric.relabel (.refl _) (pairFields.right _ _) (.refl _) (Proof.conjRight kids))
  exact .conjIntro ok ((mapTwo (paramCourse Ledger.Physical.step) (.conjLeft ok) (.refl _)).eqTrans
    (Ledger.Physical.combine l r))

def joinTree (w f h x y a d : Term n) :=
  TreeScan.node (Cert.header (targetJoin f h) (evidencePair x y) w .zero) a d

def pairUp (l : Proof Δ (verified k N table p b log w f x a))
    (r : Proof Δ (verified k N table p b log w h y d)) :
    Proof Δ (verified k N table p b log w (targetJoin f h) (evidencePair x y)
      (joinTree w f h x y a d)) :=
  .conjIntro (Nested.combine .zero (.conjLeft l) (.conjLeft r))
    (Ledger.Physical.combine (.conjRight l) (.conjRight r))

def proofValue (u x : Term n) :=
  tagTerm 3 (pair u (evidencePair TriggerDraw.atom (evidencePair TriggerDraw.atom x)))

def proofCode (w u j l c x z : Term n) :=
  let env := Env.extended false w u
  let lo := joinCode 2 (plus j .one) .zero
  let hi := joinCode 2 .zero (plus l .one)
  let tail := joinTree env hi (inner c) TriggerDraw.atom x (Depth.atom env hi TriggerDraw.atom) z
  let body := joinTree env lo (targetJoin hi (inner c)) TriggerDraw.atom (evidencePair TriggerDraw.atom x)
    (Depth.atom env lo TriggerDraw.atom) tail
  let f := tagTerm 10 (targetJoin lo (targetJoin hi (inner c)))
  TreeScan.node (Cert.header f (proofValue u x) w .zero) body .zero

def pack (self : Proof Δ (Travel.Agreement.agrees (snapshot k p b) u u))
    (lo : Proof Δ (boundedEdge (snapshot k p b)
      (pt (Env.extended false w u) (plus j .one)) (pt (Env.extended false w u) .zero)))
    (hi : Proof Δ (boundedEdge (snapshot k p b)
      (pt (Env.extended false w u) .zero) (pt (Env.extended false w u) (plus l .one))))
    (ok : Proof Δ (archived k N table p b log (size log) (Env.extended false w u) (inner c) x z)) :
    Proof Δ (verified k N table p b log w (.unary TriggerKeys.insertKey (pair j (pair l c)))
      (proofValue u x) (proofCode w u j l c x z)) := by
  have all := pairUp (order N table log lo) (pairUp (order N table log hi) (core ok))
  have tree := Nested.packObject .zero .zero self (Proof.conjLeft all)
  exact .conjIntro (Parametric.relabel (.refl _) (Support.Check.Origin.insertKey j l c).symmEq (.refl _) tree)
    (Ledger.Physical.object (.conjRight all))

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
