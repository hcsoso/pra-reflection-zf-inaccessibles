import TimeTravelZF.BoundaryMixedRepeat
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

namespace Mixed

variable {dst : Row n}

def retry (k : Nat) (N v : Term n) (src dst : Row n) :=
  let u := debit src.board
  let x := Series.handle k N src.log u .zero 0
  let z := Series.handle k N src.log u .zero 1
  issueTravel k dst.log dst.board (addr (image k v x) (image k v z) (image k v z) x) .one

def retryOK (link : Proof Δ (copiedPair k cfg.budget v q src dst))
    (credit : Proof Δ (Internal.lower (remaining cfg.budget q) (.unary .succ .one)))
    (grade : Proof Δ (.eq dst.grade .one)) :
    let ticket := retry k cfg.budget v src dst
    Proof Δ (commandGuard k cfg dst (raw ticket) ticket) := by
  let N := cfg.budget
  let x := Series.handle k N src.log (debit src.board) .zero 0
  let A := Reserve.time k N src.log (debit src.board) .zero 0
  have pos := positiveOf (extendBound credit (incBound (fitOfGap (zeroAdd .one))))
  have guards := (ChoiceBatch.unpack link).guards pos
  have enough := replaceBound (Reserve.amount .zero A (remaining N q)
    (translated k v (indices x))).symmEq (.refl _) credit
  exact travelOK (travelEq (.refl _) (.refl _) guards) guards enough
    (replaceBound grade.symmEq (.refl _) (withinSelf .one))

def options (k : Nat) (policy : Program 3) (g i p b : Term n) :=
  let N := (header g).budget
  let v := callerPage k N p b
  let j := Ordinary.bump 4 i
  let dst := now k policy g j
  let ok := fun (src : Row n) =>
    let t := retry k N v src dst
    standardGuard k (fst g) (reg k policy g j) t
  Formula.conj (ok (now k policy g (.unary .succ i)))
    (ok (now k policy g (Ordinary.bump 2 i)))

def optionsOf (done : Proof Δ (finishedAt k policy g i p b (.unary .succ (.unary .succ L)))) :
    Proof Δ (options k policy g i p b) := by
  have last := Proof.conjRight (Proof.conjRight done)
  have ret := Proof.conjLeft last
  have dst := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight ret)))
  have links := Proof.conjRight last
  have cap := Proof.conjRight (Proof.conjRight (Proof.conjRight links))
  have credit := extendBound cap (incBound (incBound (fitOfGap (zeroAdd L))))
  exact .conjIntro (retryOK (cfg := header g) (.conjLeft links) credit (.conjLeft dst))
    (retryOK (cfg := header g) (.conjLeft (.conjRight links)) credit (.conjLeft dst))

def repeatLaw (k : Nat) (policy driver : Program 3) (a i x p b : Term n) :=
  let g := SourceBudget.input k a
  Formula.imp (inputsAt k policy g i x p b)
    (.imp (commandsAt k policy driver g i x p b)
      (.conj (finishedAt k policy g i p b (.numeral 12))
        (.conj (options k policy g i p b)
          ((reduction k policy (SourceBudget.fuel k)).legalAt a (Ordinary.bump 4 i)))))

def repeatLawProof (k : Nat) (policy driver : Program 3) (a i x p b : Term n) :
    Proof Δ (repeatLaw k policy driver a i x p b) := by
  let g := SourceBudget.input k a
  let args := inputsAt k policy g i x p b
  let cmd := commandsAt k policy driver g i x p b
  have done := repeatAt (Δ := cmd :: args :: Δ) (policy := policy) (driver := driver)
    (i := i) (p := p) (b := b) (x := x)
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero))
    (sourceFloor k a)
  have ret := Proof.conjLeft (Proof.conjRight (Proof.conjRight done))
  exact .impIntro (.impIntro (.conjIntro done (.conjIntro (optionsOf done)
    (legal (.conjLeft ret)))))

def repeatInPRA (k : Nat) (policy driver : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (repeatLaw k policy driver
      (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))) := by
  repeat apply Proof.allIntro
  exact repeatLawProof k policy driver _ _ _ _ _
end Mixed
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
