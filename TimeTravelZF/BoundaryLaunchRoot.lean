import TimeTravelZF.BoundaryBankSeed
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


def amount (c : Term n) := Term.unary .succ (.unary .succ c)
def limit (c : Term n) := Term.unary .succ (amount c)

def root (k : Nat) (c a : Term n) :=
  packInput (limit c) (BankSeed.log k (amount c))
    (BankSeed.board k (amount c)) c .zero (.numeral k)
    (.numeral k) (.numeral (k+1)) (BankSeed.tape k) a

def readRoot (k : Nat) (c a : Term n) :
    Fields Δ (root k c a) (limit c) (BankSeed.log k (amount c))
      (BankSeed.board k (amount c)) c .zero (.numeral k)
      (.numeral k) (.numeral (k+1)) (BankSeed.tape k) a :=
  fields _ _ _ _ _ _ _ _ _ _

def incomingRoot (k : Nat) (c a : Term n) :
    Proof Δ (incoming k (fst (root k c a)) (prior (root k c a))) := by
  let N := amount c
  let i := Term.numeral (n := n) k
  have w := BankSeed.sizeEq (Δ := Δ) k N
  exact (readRoot k c a).enter (BankSeed.result k N) (BankSeed.controlsEq k N) (withinSelf i)
    (replaceBound w.symmEq (.refl _) (Raise.numeralLe (k+1) (k+3) (by omega)))
    (replaceBound w.symmEq (.refl _) (Raise.numeralLe (k+2) (k+3) (by omega)))

def validRoot (k : Nat) (c a : Term n) :
    Proof Δ (Identity.state k (header (root k c a)).archive (header (root k c a)).base) :=
  (readRoot k c a).preserve (BankSeed.valid _ _)

def begin (k : Nat) (policy : Program 3) (c a : Term n) :
    Proof Δ (.conj (current k policy (root k c a) .zero)
      (Identity.atRow k policy (root k c a) .zero)) :=
  .conjIntro (base policy (incomingRoot k c a)) (Identity.start policy (validRoot k c a))

def funded (k : Nat) (driver : Program 3) (h m a : Term n) :
    Proof Δ (Ordinary.entry (here k driver (root k (Ordinary.budget h m) a) .zero).board h) := by
  have F := readRoot (Δ := Δ) k (Ordinary.budget h m) a
  exact Ordinary.startEntry (a := m) k driver F.pin
    (by
      have step := replaceBound F.fuel.symmEq (.refl _) (withinSelf (Ordinary.budget h m))
      iterate 6 apply withinNext
      exact step)

end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
