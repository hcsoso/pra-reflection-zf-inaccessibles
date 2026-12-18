import TimeTravelZF.BoundaryTableNestedLinkedBookCollectArithmeticUnary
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

namespace ArithmeticReturn
variable {ρ : Program 2}

def Clear (Δ : List (Formula n)) (ρ : Program 2) (N p s log f : Term n) :=
  ∀ {y g x c : Term n}, Proof Δ (compatible g f) →
    Proof Δ (Parametric.valid ρ N p s log y g x c) → Proof Δ (Deep.ok c)

def negative : Clear Δ ρ N p s log (Exit.neg f) := by
  intro y g x c same tree
  have eq := Cert.Vault.Dynamic.reveal (j := 7) ((Proof.conjLeft (Links.weak same)).eqTrans (headEq _ _))
  have dst := Parametric.relabel (.refl _) eq (.refl _) tree
  exact Nested.Right.ArithmeticCopy.recertify (.conjLeft dst) (Deep.make _ _
    (.conjIntro (Truth.denial _ _ _) (.conjIntro (inactive (by decide))
      (.conjIntro (inactive (by decide)) (inactive (by decide))))))

def edge : Clear Δ ρ N p s log (joinCode 2 a b) := by
  intro y g x c same tree
  have eq := Cert.Vault.Dynamic.reveal (j := 1) ((Proof.conjLeft (Links.weak same)).eqTrans (headEq _ _))
  have dst := Parametric.relabel (.refl _) eq (.refl _) tree
  have e := (Library.Partial.Walk.start (Δ := Δ) true (tagTerm 2 (tl g)) (Env.nums y)).eqTrans
    (Library.Partial.Walk.atom true 2 (by decide) _ _ _)
  exact Nested.Right.ArithmeticCopy.recertify (.conjLeft dst) (Deep.make _ _
    (.conjIntro (.conjIntro (Truth.change e.symmEq (.conjIntro (inactive (by decide))
      (inactive (by decide)))) (inactive (by decide))) (.conjIntro (inactive (by decide))
      (.conjIntro (inactive (by decide)) (inactive (by decide))))))

def both (left : Clear Δ ρ N p s log a) (right : Clear Δ ρ N p s log b) :
    Clear Δ ρ N p s log (joinCode 9 a b) := by
  intro y g x c same tree
  have eq := Cert.exposePair ((Proof.conjLeft (Links.weak same)).eqTrans (headEq _ _))
  have dst := Parametric.relabel (.refl _) eq (.refl _) tree
  have cmp := Cert.ordered (Links.join (Links.formulaEq eq.symmEq) same)
  have children := Proof.conjRight (Parametric.split dst)
  have l := left (Proof.conjLeft cmp)
    (Parametric.relabel (.refl _) (pairFields.left _ _) (.refl _) (.conjLeft children))
  have r := right (Proof.conjRight cmp)
    (Parametric.relabel (.refl _) (pairFields.right _ _) (.refl _) (.conjRight children))
  exact Nested.Right.ArithmeticCopy.recertify (.conjLeft dst) (Deep.combine l r)

def binder (body : Clear Δ ρ N p s log a) : Clear Δ ρ N p s log (tagTerm 10 a) := by
  intro y g x c same tree
  have eq := Cert.Vault.Dynamic.reveal (j := 9) ((Proof.conjLeft (Links.weak same)).eqTrans (headEq _ _))
  have dst := Parametric.relabel (.refl _) eq (.refl _) tree
  have cmp := Signature.unbind (Links.join (Links.formulaEq eq.symmEq) same)
  have ok := body cmp (.conjRight (.conjRight (Parametric.object dst)))
  exact Nested.Right.ArithmeticCopy.recertify (.conjLeft dst) (Deep.make _ _
    (.conjIntro (.conjIntro (Truth.change (Cert.Vault.Dynamic.object true (tl g) (Env.nums y)).symmEq
      (.conjIntro (inactive (by decide)) (inactive (by decide)))) (inactive (by decide)))
      (.conjIntro (inactive (by decide)) (.conjIntro (.impIntro (PRA.under _ ok)) (inactive (by decide))))))

def insertClear (x : Term n) : Clear Δ ρ N p s log (targetAt x) := by
  intro y g z c same tree
  exact binder (both edge (both edge (both negative negative)))
    (Links.join same (Links.formulaEq (Support.Check.Origin.insertKey _ _ _))) tree

def collectClear (x : Term n) : Clear Δ ρ N p s log (Collection.target x) := by
  intro y g z c same tree
  exact binder negative (Links.join same (Links.formulaEq (Support.Check.Origin.collectionKey _ _))) tree

def appendEmpty (k : Nat) (N f u b pc w : Term n)
    (old : Proof Δ (Deep.Saved.valid log shelf)) :
    Proof Δ (Deep.Saved.valid (nextLog k N log f u b pc w) (Travel.snoc shelf .zero)) := by
  let t := specialNote k N u b pc w
  let r := specialRef log f
  have noteEq := Proof.refl (Δ := Δ) t
  have pivot := Annotation.tail (Annotation.tail (Annotation.tail
    (Annotation.tail (Annotation.tail (Annotation.tail noteEq)))))
  have fields := Annotation.tail (Annotation.tail (Annotation.tail pivot))
  have ref := Annotation.head (Annotation.tail (Annotation.tail (Proof.refl (Δ := Δ) r)))
  exact append (r := r) (t := t) old (Annotation.head (.refl r))
    (cast ref (Annotation.tail fields) Deep.empty)

def joinSaved (tree : Proof Δ (Shelf.valid k N table p b log bound w
      (TreeScan.push (source z) (savedCtx z)) (TreeScan.push x (savedXs z))
      (TreeScan.push c (savedTrees shelf z))))
    (clear : Clear Δ (Nested.test k) N (Nested.world table p b) (snapshot k p b) (pair log bound) f)
    (same : Proof Δ (compatible (source z) f))
    (old : Proof Δ (Deep.Saved.valid log shelf))
    (hit : Proof Δ (pointsTo log (size log) (source z) (note z) (refAt (fst z)))) :
    Proof Δ (checks log shelf (TreeScan.push (source z) (savedCtx z)) (TreeScan.push x (savedXs z))
      (TreeScan.push c (savedTrees shelf z))) := by
  have head := Proof.conjLeft (Parametric.Checked.take (Minimum.Reply.front tree))
  exact .conjIntro old (Deep.add (Deep.Saved.fetch old hit) (clear same head))

end ArithmeticReturn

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
