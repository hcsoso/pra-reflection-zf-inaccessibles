import TimeTravelZF.BoundaryTableSpecialReturn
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

open Support.Check.Origin (leftHole rightHole)
open Travel (size)
variable {labels : Term n} {src₀ : Row n}

def result (k : Nat) (policy : Program 3) (g i p b table log pc labels w c : Term n) (src : Row n) :=
  let v := width k src.board
  let h := size src.log
  Formula.conj (checks (header g).budget labels w v c h)
    (bothSaved k policy g i p b table log pc (leftHole c) (rightHole c)
      (triggerFrame 3 w v c h) (triggerFrame 4 w v c h))

def prices (N c : Term n) :=
  Formula.conj (Internal.lower N (.unary .succ (required (leftHole c))))
    (.conj (Internal.lower N (.unary .succ (required (rightHole c))))
      (Internal.lower N (Support.Check.Origin.charge c)))

def complete (table log pc : Term n)
    (step : Proof Δ (matchesRow (Batch.Mixed.now k policy g i)
      (History.Insertion.issue k (header g) src₀ x)))
    (left : Proof Δ (Batch.Mixed.pairResult k policy g i))
    (right : Proof Δ (Batch.Mixed.pairResult k policy g (.unary .succ i)))
    (ret : Proof Δ (Batch.Mixed.returned k policy g (Ordinary.bump 2 i) p b))
    (early : Proof Δ (Env.live (width k src₀.board) (Env.obj w)))
    (sync : Proof Δ (.eq (size labels) (size src₀.log)))
    (paid : Proof Δ (prices (header g).budget c)) :
    Proof Δ (result k policy g i p b table log pc labels w c src₀) := by
  have first := Proof.conjLeft paid
  have second := Proof.conjLeft (Proof.conjRight paid)
  have both := bothEarly step left early c
  exact .conjIntro (checkTriggers w _ sync (withinPrev first) (withinPrev second)
    (.conjRight (.conjRight paid)))
    (bothCopied table log pc left right ret (.conjLeft both) (.conjRight both) first second)

def law (k : Nat) (policy driver : Program 3) (a i x p b table log pc labels w c : Term n) :=
  let g := SourceBudget.input k a
  let src := Batch.Mixed.now k policy g i
  Formula.imp (Batch.Mixed.inputsAt k policy g i x p b)
    (.imp (Batch.Mixed.commandsAt k policy driver g i x p b)
    (.imp (Env.live (width k src.board) (Env.obj w))
    (.imp (.eq (size labels) (size src.log))
    (.imp (prices (header g).budget c)
      (result k policy g (.unary .succ i) p b table log pc labels w c src)))))

def lawProof (k : Nat) (policy driver : Program 3) (a i x p b table log pc labels w c : Term n) :
    Proof Δ (law k policy driver a i x p b table log pc labels w c) := by
  let g := SourceBudget.input k a
  let src := Batch.Mixed.now k policy g i
  let Ξ := prices (header g).budget c :: Formula.eq (size labels) (size src.log) ::
    Env.live (width k src.board) (Env.obj w) :: Batch.Mixed.commandsAt k policy driver g i x p b ::
    Batch.Mixed.inputsAt k policy g i x p b :: Δ
  have old : Proof Ξ (Batch.Mixed.inputsAt k policy g i x p b) :=
    .logical (.premise (.succ (.succ (.succ (.succ .zero)))))
  have cmd : Proof Ξ (Batch.Mixed.commandsAt k policy driver g i x p b) :=
    .logical (.premise (.succ (.succ (.succ .zero))))
  have step := Batch.Mixed.insertStep (.conjLeft old) (.conjLeft cmd) (.conjLeft (.conjRight old))
  have done := Batch.Mixed.repeatAt old cmd (Batch.Mixed.sourceFloor k a)
  have last := Proof.conjRight done
  repeat apply Proof.impIntro
  exact complete table log pc (.conjRight step) (.conjLeft done) (.conjLeft last)
    (.conjLeft (.conjRight last)) (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero))

def copyInPRA (k : Nat) (policy driver : Program 3) : Proof (n := 0) []
    (.all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all (law k policy driver
      (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))) := by
  repeat apply Proof.allIntro
  exact lawProof k policy driver _ _ _ _ _ _ _ _ _ _ _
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
