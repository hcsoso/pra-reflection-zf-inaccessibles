import TimeTravelZF.BoundaryTableNestedRecords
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

namespace Records

def draw (old : Proof Δ (holds k scanner P table src.log log shelf))
    (ok : Proof Δ (drawing k cfg src dst d g m r s a i f x)) :
    Proof Δ (holds k scanner P table dst.log log shelf) :=
  .conjIntro (.conjLeft old) (Store.relocate (.conjLeft (.conjRight (.conjRight ok)))
    (Store.growArchive (chargedBody d g m r s) (.conjRight old)))

def batch (old : Proof Δ (holds k scanner P table src.log log shelf))
    (ok : Proof Δ (pairing k cfg src dst d g m r s a)) :
    Proof Δ (holds k scanner P table dst.log log shelf) := by
  let b := chargedBody d g m r s
  have first := Store.growArchive b (Proof.conjRight old)
  exact .conjIntro (.conjLeft old) (Store.relocate (.conjLeft (.conjRight (.conjRight ok)))
    (Store.growArchive (Series.body k cfg.budget src.log b a 1) first))

def anyDraw (old : Proof Δ (holds k scanner P table src.log log shelf))
    (ok : Proof Δ (eitherDraw k cfg src dst d g m r s a i f x)) :
    Proof Δ (holds k scanner P table dst.log log shelf) :=
  casesOf ok (draw (PRA.under _ old) (.logical (.premise .zero)))
    (batch (PRA.under _ old) (.logical (.premise .zero)))

def back (old : Proof Δ (holds k scanner P table src.log log shelf))
    (ok : Proof Δ (returning k cfg src dst x y s r a d v g w)) :
    Proof Δ (holds k scanner P table dst.log log shelf) := by
  have h1 := Proof.conjRight ok
  have h2 := Proof.conjRight h1
  have h3 := Proof.conjRight h2
  have h4 := Proof.conjRight h3
  have h5 := Proof.conjRight h4
  have h6 := Proof.conjRight h5
  have h7 := Proof.conjRight h6
  have h8 := Proof.conjRight h7
  have h9 := Proof.conjRight h8
  have h10 := Proof.conjRight h9
  have h11 := Proof.conjRight h10
  exact .conjIntro (.conjLeft old) (Store.relocate (.conjLeft (.conjRight h11)) (.conjRight old))

def reset (old : Proof Δ (holds k scanner P table src.log log shelf))
    (ok : Proof Δ (descending k cfg src dst d g m s x)) :
    Proof Δ (holds k scanner P table dst.log log shelf) :=
  .conjIntro (.conjLeft old) (Store.relocate (.conjLeft (.conjRight (.conjRight ok))) (.conjRight old))

def other (old : Proof Δ (holds k scanner P table src.log log shelf))
    (ok : Proof Δ (.imp (descending k cfg src dst d g m c j).neg
      (returning k cfg src dst x y s r a A v B w))) :
    Proof Δ (holds k scanner P table dst.log log shelf) :=
  casesOf ok (reset (PRA.under _ old) (.logical (.premise .zero)))
    (back (PRA.under _ old) (.logical (.premise .zero)))

def transition (old : Proof Δ (holds k scanner P table src.log log shelf))
    (ok : Proof Δ (History.transition k cfg src dst t)) :
    Proof Δ (holds k scanner P table dst.log log shelf) :=
  casesOf ok (anyDraw (PRA.under _ old) (.logical (.premise .zero)))
    (other (PRA.under _ old) (.logical (.premise .zero)))

def ready (k : Nat) (init : Program 1) (emit decide scanner : Program 3)
    (a i table log shelf labels : Term n) :=
  let g := SourceBudget.input k a
  let src := Batch.Mixed.now k (strategy k init emit decide) g i
  Formula.conj (current k init emit decide g i labels log)
    (holds k scanner a table src.log log shelf)

def beginInPRA (k : Nat) (init : Program 1) (emit decide scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (ready k init emit decide scanner (.var 1) .zero (.var 0) .zero .zero
      (initial k (strategy k init emit decide) (SourceBudget.input k (.var 1)))))) :=
  .allIntro (.allIntro (.conjIntro
    (.conjIntro (Inputs.empty _ _) (.conjIntro (startTape _ _ _ _ _)
      (.conjIntro (initializeSize _) (Safe.nil _ _ _ _ _))))
    (.conjIntro (SourceLog.initial _ _ _) (Store.initial _ _ _ _))))

def plain (old : Proof Δ (ready k init emit decide scanner a i table log shelf labels))
    (cmd : Proof Δ (.eq (Batch.Mixed.action k (strategy k init emit decide) (SourceBudget.input k a) i)
      (Batch.Mixed.original t)))
    (ok : Proof Δ (Batch.standardGuard k (fst (SourceBudget.input k a))
      (Batch.Mixed.reg k (strategy k init emit decide) (SourceBudget.input k a) i) t)) :
    let pol := strategy k init emit decide
    let g := SourceBudget.input k a
    let new := extend labels (Batch.Mixed.now k pol g i).log (Batch.Mixed.now k pol g (.unary .succ i)).log
    Proof Δ (ready k init emit decide scanner a (.unary .succ i) table log shelf new) := by
  have move := accept (.conjLeft (.conjLeft old)) cmd ok
  exact .conjIntro (Labels.ordinary (.conjLeft old) cmd ok)
    (transition (.conjRight old) (.conjRight (.conjRight move)))

def plainLaw (k : Nat) (init : Program 1) (emit decide scanner : Program 3)
    (a i table log shelf labels t : Term n) :=
  let pol := strategy k init emit decide
  let g := SourceBudget.input k a
  let new := extend labels (Batch.Mixed.now k pol g i).log (Batch.Mixed.now k pol g (.unary .succ i)).log
  Formula.imp (ready k init emit decide scanner a i table log shelf labels)
    (.imp (.eq (Batch.Mixed.action k pol g i) (Batch.Mixed.original t))
    (.imp (Batch.standardGuard k (fst g) (Batch.Mixed.reg k pol g i) t)
      (ready k init emit decide scanner a (.unary .succ i) table log shelf new)))

def plainInPRA (k : Nat) (init : Program 1) (emit decide scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (plainLaw k init emit decide scanner
      (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro (.impIntro (plain (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))

def blockLaw (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i x p b table log pc labels w c y shelf : Term n) :=
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  let src := Batch.Mixed.now k pol g i
  let out := finalLog k pol g i log pc w c src
  Formula.imp (before k init rest decide a i x p b log labels w c y)
    (.imp (holds k scanner a table src.log log shelf)
    (.conj (Block.finished k init rest decide a i x p b table log pc labels w c (data w c y))
      (ready k init (Block.tickets k rest) (Block.updatesAt decide) scanner a (Ordinary.bump 4 i)
        table out (padLabels shelf 2) (labelsAfter labels w c))))

def blockProof (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i x p b table log pc labels w c y shelf : Term n) :
    Proof Δ (blockLaw k init rest decide scanner a i x p b table log pc labels w c y shelf) := by
  let g := SourceBudget.input k a
  let src := Batch.Mixed.now k (Block.policyAt k init rest decide) g i
  let Q := before k init rest decide a i x p b log labels w c y
  let R := holds k scanner a table src.log log shelf
  have pre : Proof (R :: Q :: Δ) Q := .logical (.premise (.succ .zero))
  have old : Proof (R :: Q :: Δ) R := .logical (.premise .zero)
  have trace := Block.trace (Proof.conjLeft (Proof.conjRight pre))
  have step := Batch.Mixed.insertStep (.conjLeft (.conjLeft pre)) (.conjLeft (.conjLeft trace))
    (.conjLeft (.conjRight (.conjRight pre)))
  have done := Labels.play table pc pre
  have kept := through pc w c (.conjRight step) (.conjLeft (.conjLeft done)) old
  exact .impIntro (.impIntro (.conjIntro (.conjLeft done) (.conjIntro (.conjRight done) kept)))

def blockInPRA (k : Nat) (init : Program 1) (rest decide scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all
      (blockLaw k init rest decide scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7)
        (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  exact blockProof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

end Records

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
