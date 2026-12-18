import TimeTravelZF.BoundaryTableNestedLinkedMatch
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

def returnTree (k : Nat) (z w f q : Term n) :=
  let value := fst (snd (snd q))
  let code := snd (snd (snd q))
  Path.Retain.rebuild .zero (ProofTree.Context.resume (note z)) (source z) value code
    .zero (Nested.Right.moved k (Shelf.saved z) w) f

def restored (k : Nat) (N table log shelf z w f q : Term n) (dst : Row n) :=
  let value := fst (snd (snd q))
  let tree := returnTree k z w f q
  Formula.conj (Shelf.valid k N table dst.log dst.board log (size log) (ProofTree.Context.resume (note z))
    (TreeScan.push (source z) (savedCtx z)) (TreeScan.push value (savedXs z))
    (TreeScan.push tree (savedTrees shelf z))) (.eq (Cert.pointer tree) (Cert.pointer (snd (snd (snd q)))))

def restore (matched : Proof Δ (matchAt k w f z dst))
    (tail : Proof Δ (contextAt k N table log shelf z dst))
    (result : Proof Δ (ReturnCode.answer k N table dst.log dst.board log labels
      (Nested.Right.moved k (Shelf.saved z) w) f q)) :
    Proof Δ (restored k N table log shelf z w f q dst) := by
  have tree := Proof.conjLeft (Proof.conjLeft (Proof.conjRight (Proof.conjRight result)))
  exact .conjIntro (Shelf.insert tail (Path.Retain.PhysicalReturn.rebuildValid matched tree))
    (Path.Retain.samePacket _ _ _ _ _ _ _ _)

def returned (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i x table log pc labels w y shelf ctx cs : Term n) :=
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  let src := Batch.Mixed.now k pol g i
  let dst := Batch.Mixed.now k pol g (Ordinary.bump 4 i)
  let c := bodyArg x
  let out := finalLog k pol g i log pc w c src
  let code := Block.queued k init rest decide g (Ordinary.bump 4 i)
  let answer := Term.binary (ReturnCode.direct k) g code
  Formula.conj (resumed k init rest decide scanner a i x table log pc labels w y shelf ctx cs)
    (restored k (header g).budget table out (padLabels shelf 2) (keyAt x ctx cs) w (targetAt x) answer dst)

def evidenceAt (pre : Proof Δ (entry k init rest decide scanner a i x table log pc labels w y shelf ctx xs cs))
    (path : Proof Δ (post k init rest decide a i x w
      (carry k (Block.policyAt k init rest decide) (SourceBudget.input k a) i x log pc w y ctx cs) ctx cs)) :
    let g := SourceBudget.input k a
    let pol := Block.policyAt k init rest decide
    let src := Batch.Mixed.now k pol g (Ordinary.bump 3 i)
    let f := targetAt x
    let Y := owner (Inputs.pick ctx cs (Exit.neg f))
    let X := Inputs.pick ctx xs (Exit.neg f)
    Proof Δ (.conj (equalEnv w Y)
      (Nested.recovered k (header g).budget table src.log src.board log (size log) Y f X (keyAt x ctx cs))) := by
  have step := Proof.conjLeft path
  have run := Proof.conjLeft (Proof.conjRight path)
  have h := Proof.conjLeft pre
  have h₃ := Proof.conjRight (Proof.conjRight (Proof.conjRight h))
  have h₅ := Proof.conjRight (Proof.conjRight h₃)
  have h₆ := Proof.conjRight h₅
  have keys := scan (Proof.conjLeft h₆) (Proof.conjLeft h₅)
  have rows := Proof.conjLeft (Proof.conjRight h₆)
  have neg := Shelf.select rows (Proof.conjRight (Proof.conjRight (Proof.conjRight keys)))
  have inserted := Nested.Right.onInsert step (Proof.conjLeft neg)
  have first := Nested.Right.onPair (Proof.conjLeft run) inserted
  have second := Nested.Right.onPair (Proof.conjLeft (Proof.conjRight run)) first
  exact .conjIntro (.conjRight neg) (Nested.denial second)

def returnProof (pre : Proof Δ (entry k init rest decide scanner a i x table log pc labels w y shelf ctx xs cs)) :
    Proof Δ (returned k init rest decide scanner a i x table log pc labels w y shelf ctx cs) := by
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  have done := resume pre
  have top := Proof.conjLeft done
  have path := Proof.conjLeft top
  have run := Proof.conjLeft (Proof.conjRight path)
  have neg := evidenceAt pre path
  have caller := Proof.conjRight (Proof.conjRight done)
  have land := arrive (policy := pol) (g := g) (i := Ordinary.bump 3 i) (Proof.conjRight neg)
    (Proof.conjLeft neg) (Proof.conjRight (Proof.conjRight run))
    (Proof.conjLeft caller) (Proof.conjLeft (Proof.conjRight caller))
  exact .conjIntro done (restore (.conjLeft land) (.conjRight land) (.conjRight top))

def returnLaw (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i x table log pc labels w y shelf ctx xs cs : Term n) :=
  Formula.imp (entry k init rest decide scanner a i x table log pc labels w y shelf ctx xs cs)
    (returned k init rest decide scanner a i x table log pc labels w y shelf ctx cs)

def returnInPRA (k : Nat) (init : Program 1) (rest decide scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (returnLaw k init rest decide scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (returnProof (.logical (.premise .zero)))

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
