import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyController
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

namespace Replay
namespace SetReply
open Reindex
open Shelf (liveTree returnedTree)
open Support.Check.Origin (insMatrix colMatrix colHole)
open Support.Check.Scope (bodyOf argsOf)
variable {args vals certs origin : Term n} {fallback other alternate : Program 3}

namespace Ticket
variable {tape : Term n} {ρ : Program 2}
open Support.Check.Origin (label)

open Support.Check (rep)

def incoming (k : Nat) (labels tape N p b table log z x c : Term n) :=
  let t := note z
  let v := Annotation.frame t
  let s := snapshot k p b
  Formula.conj (.eq (size labels) (size p)) (.conj (.eq (size tape) (size p))
    (.conj (valid k labels tape N p table log) (.conj (Seal.Match.valid labels tape N)
      (.conj (Safe.insertion true N s labels t (refAt (fst z)))
        (.conj (Travel.slot (dots s) (rep v) (Support.point N (rep v) (Exit.key v) .zero))
          (.conj (certified k N table p b log labels (ProofTree.Context.resume t) (source z) x c)
            (Seal.Tree.ok labels tape (size tape) s c)))))))

def prepare (h : Proof Δ (incoming k labels tape N p b table log z x c)) :
    let t := note z
    let v := Annotation.frame t
    Proof Δ (prepared k labels tape N p b table log (Exit.key v) (bodyOf v) (argsOf v)
      (ProofTree.Context.resume t) x c) := by
  let t := note z
  let v := Annotation.frame t
  have prior := Proof.conjRight (Proof.conjRight h)
  have service := Proof.conjRight (Proof.conjRight prior)
  have info := Proof.conjRight (Proof.conjLeft service)
  have src := Proof.conjRight (Proof.conjRight info)
  have fact := Proof.conjLeft src
  have sc := Support.Check.Scope.extract (Proof.conjRight (Proof.conjRight src))
  have frame := ProofTree.Context.branchEnv (Δ := Δ) (Annotation.counter t) v
  have obj := (Proof.conjLeft frame).eqTrans (PairRange.nonempty (Proof.conjLeft sc)).symmEq
  have nums := (Proof.conjRight frame).eqTrans (Proof.conjLeft (Proof.conjRight (Proof.conjRight sc)))
  have pt := (Env.readMap obj .zero).eqTrans (Env.first _ _)
  have point := Proof.conjLeft (Proof.conjRight service)
  have tree := Proof.conjRight (Proof.conjRight service)
  have eq := mapTwo .pairCode (.refl (Exit.key v)) (mapTwo .pairCode (.refl N) (mapOne Lists.indices pt))
  have tag := mapTwo .pairCode (Proof.refl (Δ := Δ) Term.zero) eq
  have read := ((mapTwo Lists.lookup (.refl _) pt).eqTrans point).eqTrans (mapOne .succ tag.symmEq)
  refine .conjIntro (.conjLeft h) (.conjIntro (.conjLeft (.conjRight h))
    (.conjIntro (.conjLeft prior) (.conjIntro (.conjLeft (.conjRight prior))
      (.conjIntro read (.conjIntro (.conjRight (.conjRight fact)) ?_)))))
  exact .conjIntro (replaceBound pt.symmEq (.refl _) (.conjLeft (.conjLeft info)))
    (.conjIntro (obj.eqTrans (mapTwo .nodeCode pt.symmEq (.refl _))) (.conjIntro nums
      (.conjIntro (SetReply.relabel (.conjLeft fact) (.conjLeft tree)) (.conjRight tree))))

def takeRight (k : Nat) (policy : Program 3) (a i labels tape table log z x c : Term n) :=
  let g := SourceBudget.input k a
  let r := Batch.Mixed.now k policy g i
  Formula.conj (Inputs.passes (Batch.Mixed.check k policy) i g)
    (.conj (Batch.Mixed.active k policy g i)
      (.conj (Batch.Mixed.atPair k policy g i)
        (.conj (nonzeroTerm (Frame.fuel r.board))
          (incoming k labels tape (header g).budget r.log r.board table log z x c))))

def takeLaw (k : Nat) (policy : Program 3) (a i labels tape table log z x c : Term n) :=
  Formula.imp (takeRight k policy a i labels tape table log z x c)
    (finished k policy a i labels tape table log (bodyOf (Annotation.frame (note z)))
      (ProofTree.Context.resume (note z)) x c)

def takeProof (k : Nat) (policy : Program 3) (a i labels tape table log z x c : Term n) :
    Proof Δ (takeLaw k policy a i labels tape table log z x c) := by
  have h := branchAssumption (Δ := Δ) (takeRight k policy a i labels tape table log z x c)
  have rest := Proof.conjRight h
  have job := Proof.conjRight (Proof.conjRight rest)
  exact .impIntro (execute (key := Exit.key (Annotation.frame (note z))) (xs := argsOf (Annotation.frame (note z)))
    (.conjIntro (.conjLeft h) (.conjIntro (.conjLeft rest) (.conjIntro (.conjLeft (.conjRight rest))
      (.conjIntro (.conjLeft job) (prepare (.conjRight job)))))))

def takeInPRA (k : Nat) (policy : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (takeLaw k policy (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))) := by
  repeat apply Proof.allIntro
  exact takeProof _ _ _ _ _ _ _ _ _ _ _

end Ticket
end SetReply
end Replay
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
