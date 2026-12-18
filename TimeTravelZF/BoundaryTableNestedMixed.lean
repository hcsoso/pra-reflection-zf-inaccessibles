import TimeTravelZF.BoundaryTableNestedTrip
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
variable {dst : Term n}

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (carryAgreement)
open Copy
namespace Right
open ObjectWalk ObjectWalk.Joint
open Travel.Agreement.Occurrence
variable {ar : Term n}

open Lowering
open ProofTree.Move (form proofAt)
open ProofTree.Context (owner)
open Cert (header pointer details)
open ProofTree.Path (pick gap useLeft useRight)

open Denials (rank)
open Path.Copy (L R)
variable {src₀ dst₀ : Row n} {Y Z : Term n}

def across (pc w d : Term n)
    (step : Proof Δ (matchesRow (Batch.Mixed.now k policy g (.unary .succ i))
      (History.Insertion.issue k (header g) src₀ a)))
    (post : Proof Δ (Batch.Mixed.post k policy g i p b))
    (old : Proof Δ (archived k (header g).budget table src₀.log src₀.board log bound y f x c))
    (paid : Proof Δ (Internal.lower (header g).budget (.unary .succ (required f)))) :
    let N := (header g).budget
    let v := Batch.Mixed.callerPage k N p b
    let q := Batch.Mixed.callerFields k N p b
    let dst := Batch.Mixed.now k policy g (Ordinary.bump 4 i)
    Proof Δ (ready k N table dst.log dst.board (finalLog k policy g i log pc w d src₀)
      bound v y f (Right.run k v q c)) := by
  have first := onPair (Proof.conjLeft post) (onInsert step old)
  have second := onPair (Proof.conjLeft (Proof.conjRight post)) first
  have back := onMixed (Proof.conjRight (Proof.conjRight post)) second paid
  exact appendLog _ (appendLog _ back)

def together (k : Nat) (policy driver : Program 3)
    (a i o p b table log pc w d bound y f x c Y F X C : Term n) :=
  let g := SourceBudget.input k a
  let src := Batch.Mixed.now k policy g i
  let dst := Batch.Mixed.now k policy g (Ordinary.bump 4 i)
  let N := (header g).budget
  let v := Batch.Mixed.callerPage k N p b
  let q := Batch.Mixed.callerFields k N p b
  let log' := finalLog k policy g i log pc w d src
  Formula.imp (Batch.Mixed.inputsAt k policy g i o p b)
    (.imp (Batch.Mixed.commandsAt k policy driver g i o p b)
      (.imp (archived k N table src.log v log bound y f x c)
        (.imp (archived k N table src.log src.board log bound Y F X C)
          (.imp (Internal.lower N (.unary .succ (required F)))
            (.conj (archived k N table dst.log dst.board log' bound y f x c)
              (ready k N table dst.log dst.board log' bound v Y F (Right.run k v q C)))))))

def togetherProof (k : Nat) (policy driver : Program 3)
    (a i o p b table log pc w d bound y f x c Y F X C : Term n) :
    Proof Δ (together k policy driver a i o p b table log pc w d bound y f x c Y F X C) := by
  let g := SourceBudget.input k a
  let args := Batch.Mixed.inputsAt k policy g i o p b
  let cmd := Batch.Mixed.commandsAt k policy driver g i o p b
  have old : Proof (cmd :: args :: Δ) args := .logical (.premise (.succ .zero))
  have req : Proof (cmd :: args :: Δ) cmd := .logical (.premise .zero)
  have path := Batch.Mixed.repeatAt old req (Batch.Mixed.sourceFloor k a)
  have step := Proof.conjRight (Batch.Mixed.insertStep (.conjLeft old) (.conjLeft req) (.conjLeft (.conjRight old)))
  have last := Proof.conjRight path
  have post : Proof (cmd :: args :: Δ) (Batch.Mixed.post k policy g i p b) :=
    .conjIntro (.conjLeft path) (.conjIntro (.conjLeft last) (.conjLeft (.conjRight last)))
  refine .impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.conjIntro ?_ ?_)))))
  · exact Nested.across pc w d (PRA.under _ (PRA.under _ (PRA.under _ step)))
      (PRA.under _ (PRA.under _ (PRA.under _ post))) (.logical (.premise (.succ (.succ .zero))))
  · exact Right.across pc w d (PRA.under _ (PRA.under _ (PRA.under _ step)))
      (PRA.under _ (PRA.under _ (PRA.under _ post))) (.logical (.premise (.succ .zero))) assumeEq

def togetherInPRA (k : Nat) (policy driver : Program 3) : Proof (n := 0) []
    ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all (together k policy driver
      (.var 18) (.var 17) (.var 16) (.var 15) (.var 14) (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact togetherProof k policy driver _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

end Right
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
