import TimeTravelZF.BoundaryChoiceLink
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

namespace ChoiceBatch
variable {driver : Program 3}

variable {V X Y Z P T : Term n}


def fresh (k : Nat) (N p b i S t : Term n) (l : Nat) :=
  let x := Series.handle k N p b i l
  let z := Series.handle k N p b i (l+1)
  linked k N S t x z (Series.body k N p b i (l+1)) x i
    (time k N p b i l) (time k N p b i (l+1)) N (indices x) (indices z)

/-- This covers both a new pair at offset zero and the original
reserve pair at offset two. -/
def register (k : Nat) (N p b i : Term n) (l : Nat)
    (log : Proof Δ (.eq S (Series.logAt k N p b i (l+2))))
    (board : Proof Δ (.eq t (Series.body k N p b i (l+2)))) :
    Proof Δ (fresh k N p b i S t l) := by
  have hx := Series.rangeAt (Δ := Δ) (l := l) (h := l+1) k N p b i (by omega)
  let x := Series.handle k N p b i l
  let z := Series.handle k N p b i (l+1)
  have link : Link Δ k N (Series.logAt k N p b i (l+2)) (Series.body k N p b i (l+2))
      x z (Series.body k N p b i (l+1)) x i (time k N p b i l) (time k N p b i (l+1))
      N (indices x) (indices z) :=
    ⟨Series.markedAt (l := l) (h := l+2) k N p b i (by omega),
     Series.ordinaryAt (l := l) (h := l+2) k N p b i (by omega),
     Series.ordinaryAt (l := l+1) (h := l+2) k N p b i (by omega),
     Series.archived (l := l+1) (h := l+2) k N p b i (by omega),
     Series.ordinaryAt (l := l) (h := l+1) k N p b i (by omega),
     Travel.Agreement.rangeSlot hx,
     Series.rangeAt (l := l) (h := l+2) k N p b i (by omega),
     Return.selfAfter _ _ _ _ _ _ hx⟩
  exact (link.change log board).give

def registered (k : Nat) (driver : Program 3) (g i a : Term n) :=
  let now := here k driver g i
  let later := here k driver g (.unary .succ i)
  let N := (header g).budget
  let b := debit now.board
  let page := Series.body k N now.log b a 1
  Formula.conj (switched k driver g i a)
    (.conj (fresh k N now.log b a later.log later.board 0)
    (.conj (.eq (controls page) (pair (charge now.board) (pointer now.board)))
      (.eq (controls later.board) (controls page))))

def create (old : Proof Δ (current k (compile k driver) g i))
    (cmd : Proof Δ (.eq (inputAt k driver g i) (askPair a)))
    (paid : Proof Δ (nonzeroTerm (Frame.fuel (here k driver g i).board)))
    (hi : Proof Δ (Internal.lower (.numeral k) a)) :
    Proof Δ (registered k driver g i a) := by
  let now := here k driver g i
  let b := debit now.board
  let N := (header g).budget
  have step := run old cmd paid hi
  have state := Proof.conjRight (.conjRight (.conjRight step))
  have eq := Proof.conjRight state
  have page := batchControl (Δ := Δ) k N now.log b a 1
  have live := (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode eq))).eqTrans
    (batchControl k N now.log b a 2)
  exact .conjIntro step (.conjIntro (register k N now.log b a 0 (.conjLeft state) eq)
    (.conjIntro (page.eqTrans (controlEq (.refl _))) (live.eqTrans page.symmEq)))

def createInPRA (k : Nat) (driver : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.imp (current k (compile k driver) (.var 2) (.var 1))
      (.imp (.eq (inputAt k driver (.var 2) (.var 1)) (askPair (.var 0)))
      (.imp (nonzeroTerm (Frame.fuel (here k driver (.var 2) (.var 1)).board))
      (.imp (Internal.lower (.numeral k) (.var 0))
        (registered k driver (.var 2) (.var 1) (.var 0))))))))) := by
  repeat apply Proof.allIntro
  repeat apply Proof.impIntro
  exact create (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise (.succ .zero))) assumeEq

end ChoiceBatch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
