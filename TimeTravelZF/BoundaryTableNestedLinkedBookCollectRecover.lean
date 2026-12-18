import TimeTravelZF.BoundaryTableNestedLinkedBookCollectResume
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

variable {op : Program 2}

def liftAnswer (j c : Term n) :
    Head.Lift Δ op N p s log labels (.unary TriggerKeys.collectKey (pair j c)) := by
  intro y v f x a b phys rel old tree ok
  have eq := Support.Check.Origin.collectionKey (Δ := Δ) j c
  have src := Parametric.relabel (.refl _) eq (.refl _) old
  have step := Restore.recode (.refl _) eq rel
  exact Head.binder (Head.atom (j := 7) (by decide) (by decide) (by decide) (by decide) (by decide))
    phys step src tree ok

def checkAnswer (phys : Proof Δ (Ledger.Floyd.physical (snapshot k dst.log dst.board)))
    (matched : Proof Δ (matchAt k w (target x) z dst))
    (result : Proof Δ (ReturnCode.answer k N table dst.log dst.board log labels
      (Nested.Right.moved k (Shelf.saved z) w) (target x) q)) :
    Proof Δ (Head.guards labels (snapshot k dst.log dst.board) (returnTree k z w (target x) q)) := by
  have data := Proof.conjLeft (Proof.conjRight (Proof.conjRight result))
  have tree := Proof.conjLeft data
  have next := Path.Retain.PhysicalReturn.rebuildValid (h := .zero) (t := .zero) matched tree
  exact liftAnswer (firstArg x) (matrixAt x) phys (.conjRight matched) tree next (.conjRight data)

def evidence {next : Term n}
    (pre : Proof Δ (live k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next))
    (en : Proof Δ (TreeScan.enabled Replace.rule scanner x ctx)) :
    let g := SourceBudget.input k a
    let pol := Block.policyAt k init rest decide
    let src := Batch.Mixed.now k pol g (Ordinary.bump 3 i)
    let f := target x
    let Y := owner (Inputs.pick ctx cs (Exit.neg f))
    let X := Inputs.pick ctx xs (Exit.neg f)
    Proof Δ (.conj (equalEnv w Y)
      (Nested.recovered k (header g).budget table src.log src.board log (size log) Y f X (ticket x ctx cs))) := by
  have path := run pre en
  have step := Proof.conjLeft path
  have trace := Proof.conjLeft (Proof.conjRight path)
  have keys := Proof.impElim (Proof.impElim (checked a i table pc x log labels w shelf ctx xs cs next) pre) en
  have rows := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjLeft pre)))
  have neg := Shelf.select rows (Proof.conjRight (Proof.conjRight (Proof.conjLeft keys)))
  have inserted := Nested.Right.onInsert step (Proof.conjLeft neg)
  have first := Nested.Right.onPair (Proof.conjLeft trace) inserted
  have second := Nested.Right.onPair (Proof.conjLeft (Proof.conjRight trace)) first
  exact .conjIntro (.conjRight neg) (Nested.denial second)

def after (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i table pc x log labels w shelf ctx cs : Term n) :=
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  let j := Ordinary.bump 4 i
  let dst := Batch.Mixed.now k pol g j
  let code := Block.exitCode k init rest decide g i
  let out := logAt k init rest decide a i pc x log w
  let z := ticket x ctx cs
  let t := note z
  let q := Term.binary (direct k) g code
  let pool := Travel.snoc shelf .zero
  let ctx₁ := TreeScan.push (source z) (savedCtx z)
  let xs₁ := TreeScan.push (fst (snd (snd q))) (savedXs z)
  let cs₁ := TreeScan.push (returnTree k z w (target x) q) (savedTrees pool z)
  let L := padLabels labels 7
  Formula.conj (Restart.readyAt k init rest decide scanner a j table (.unary .succ (counter t))
    (Annotation.left t) out L (ProofTree.Context.resume t) pool ctx₁ xs₁ cs₁ (.binary (Resume.select k) g code))
    (.conj (current k init rest decide a j L out pool)
      (Tail.checks L (snapshot k dst.log dst.board) ctx₁ xs₁ cs₁))

def recover {next : Term n}
    (pre : Proof Δ (live k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next))
    (en : Proof Δ (TreeScan.enabled Replace.rule scanner x ctx)) :
    Proof Δ (after k init rest decide scanner a i table pc x log labels w shelf ctx cs) := by
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  have trace := Proof.conjLeft (Proof.conjRight (run pre en))
  have neg := evidence pre en
  have ret := Proof.conjRight (Proof.conjRight trace)
  have history := recoverHistory pre en
  have ready := Proof.conjLeft history
  have book := Proof.conjLeft (Proof.conjRight history)
  have result := Proof.conjRight (Proof.conjRight history)
  have caller := Proof.conjRight result
  have hit := Proof.conjLeft caller
  have store := Proof.conjLeft (Proof.conjRight caller)
  have sourceRow := Proof.conjLeft (Proof.conjRight (Proof.conjRight caller))
  have site := Selected.ordinary (policy := pol) (g := g) (i := Ordinary.bump 3 i)
    (.conjRight neg) ret sourceRow (.conjLeft result)
  have land := Selected.arrive (policy := pol) (g := g) (i := Ordinary.bump 3 i)
    (.conjRight neg) (.conjLeft neg) ret hit store
  have ans := deliver pre en
  have restored := Selected.restore (Proof.conjLeft land) (Proof.conjRight land) ans
  have top := checkAnswer (Head.physicalAt trace) (Proof.conjLeft land) ans
  have cur := Proof.conjLeft ready
  have len := Proof.conjLeft (Proof.conjRight (Proof.conjRight cur))
  have id := Proof.conjRight (Proof.conjLeft (Batch.Mixed.reached (Proof.conjLeft cur)))
  have tail := Tail.thawAt (policy := pol) (g := g) (i := Ordinary.bump 3 i)
    (.conjRight neg) ret hit store len (.conjRight id) (Book.lookup book (.conjLeft (.conjRight hit)))
  exact .conjIntro (.conjIntro ready (.conjIntro site (.conjIntro (.conjLeft restored) (Resume.choose pre en))))
    (.conjIntro book (.conjIntro (Ledger.Physical.add (.conjLeft tail) (.conjLeft top))
      (TreeCheck.add (.conjRight tail) (.conjRight top))))

def recoverLaw (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i table pc x log labels w shelf ctx xs cs next : Term n) :=
  Formula.imp (live k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next)
    (.imp (TreeScan.enabled Replace.rule scanner x ctx)
      (after k init rest decide scanner a i table pc x log labels w shelf ctx cs))

def recoverProof (a i table pc x log labels w shelf ctx xs cs next : Term n) :
    Proof Δ (recoverLaw k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next) := by
  let P := live k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next
  let E := TreeScan.enabled Replace.rule scanner x ctx
  have h : Proof (E :: P :: Δ) P := .logical (.premise (.succ .zero))
  exact .impIntro (.impIntro (recover h (.logical (.premise .zero))))

def recoverInPRA (k : Nat) (init : Program 1) (rest decide scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (recoverLaw k init rest decide scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  exact recoverProof _ _ _ _ _ _ _ _ _ _ _ _ _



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
