import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyGrow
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

variable {next more : Term n}

def earlierRows (a : Term n) (E : Ledger.Extends (rise labels) (rise next))
    (T : Ledger.Extends (rise tape) (rise more))
    (len : Proof Δ (.eq (size labels) (size p))) (pos : Proof Δ (Inputs.inRange p .zero))
    (pages : Proof Δ (Identity.archive k p))
    (old : Proof Δ (valid k labels tape N p table log)) :
    Proof Δ (Entries.allAt (inspect k) tape (Seal.Records.params next more N (savedPage p a) table log)) := by
  let cfg := Seal.Records.params next more N (savedPage p a) table log
  let i := Inputs.witness (Entries.step (inspect k)) (size tape) (pair tape cfg)
  let P := Inputs.inRange tape i
  let Q := nonzeroTerm (Env.get tape i)
  have hit := Inputs.available (Δ := P :: Δ) (g := tape) (i := i) assumeEq
  have data := Proof.impElim (PRA.under Q (decode (Entries.get (PRA.under P old) hit))) (branchAssumption _)
  exact Entries.build (.impIntro (encode (.impIntro (growTick a E T
    (PRA.under Q (PRA.under P len)) (PRA.under Q (PRA.under P pos))
    (PRA.under Q (PRA.under P pages)) data))))

def extendOne (tape z : Term n) : Ledger.Extends (rise tape) (rise (snoc tape z)) := by
  have eq : rise (snoc tape z) = snoc (rise tape) (rise z) := by
    simp only [snoc,TreeScan.push,rise,Term.rename_binary,Term.rename_zero]
  rw [eq]
  intro Γ i x hit
  exact Travel.Birth.keep _ hit

def append (E : Ledger.Extends (rise labels) (rise next))
    (len : Proof Δ (.eq (size labels) (size p))) (pos : Proof Δ (Inputs.inRange p .zero))
    (pages : Proof Δ (Identity.archive k p))
    (old : Proof Δ (valid k labels tape N p table log))
    (fresh : Proof Δ (row k next (snoc tape z) N (savedPage p a) table log z)) :
    Proof Δ (valid k next (snoc tape z) N (savedPage p a) table log) :=
  Entries.append (earlierRows a E (extendOne tape z) len pos pages old) (encode fresh)

def blankRow (k : Nat) (labels tape N p table log : Term n) :
    Proof Δ (row k labels tape N p table log .zero) :=
  .impIntro (.absurd (.impElim (branchAssumption _) (.refl _)))

def blank (a l : Term n)
    (len : Proof Δ (.eq (size labels) (size p))) (pos : Proof Δ (Inputs.inRange p .zero))
    (pages : Proof Δ (Identity.archive k p))
    (old : Proof Δ (valid k labels tape N p table log))
    (match₀ : Proof Δ (Seal.Match.valid labels tape N)) :
    Proof Δ (.conj (valid k (snoc labels l) (snoc tape .zero) N (savedPage p a) table log)
      (Seal.Match.valid (snoc labels l) (snoc tape .zero) N)) :=
  .conjIntro (append (extendOne labels l) len pos pages old (blankRow _ _ _ _ _ _ _))
    (Entries.append (Seal.Match.move (fun hit => Travel.Birth.keep l hit) match₀)
      (Seal.Match.emptyRow _ _))

def blankLaw (k : Nat) (labels tape N p table log a l : Term n) :=
  Formula.imp (.conj (.eq (size labels) (size p)) (.conj (Inputs.inRange p .zero)
    (.conj (Identity.archive k p) (.conj (valid k labels tape N p table log) (Seal.Match.valid labels tape N)))))
    (.conj (valid k (snoc labels l) (snoc tape .zero) N (savedPage p a) table log)
      (Seal.Match.valid (snoc labels l) (snoc tape .zero) N))

def blankInPRA (k : Nat) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (blankLaw k (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))) := by
  repeat apply Proof.allIntro
  apply Proof.impIntro
  have h := branchAssumption (Δ := ([] : List (Formula 8))) (Formula.conj
    (.eq (size (.var 7)) (size (.var 4))) (.conj (Inputs.inRange (.var 4) .zero)
    (.conj (Identity.archive k (.var 4)) (.conj (valid k (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2))
      (Seal.Match.valid (.var 7) (.var 6) (.var 5))))))
  have rest := Proof.conjRight h
  have data := Proof.conjRight rest
  exact blank _ _ (.conjLeft h) (.conjLeft rest) (.conjLeft data) (.conjLeft (.conjRight data))
    (.conjRight (.conjRight data))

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
