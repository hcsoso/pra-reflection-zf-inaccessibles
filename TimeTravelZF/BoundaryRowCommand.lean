import TimeTravelZF.BoundaryRowReserve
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

def write (k : Nat) (cfg : Header n) (src : Row n) (x i : Term n) : Row n :=
  let b := debit src.board
  { src with
    log := pagesAt k cfg.budget src.log b x i
    board := boardAt k cfg.budget src.log b x i
    tape := addMove k src.tape .draw (batchCode k b x i) }

def allowed (k : Nat) (src : Row n) (x : Term n) :=
  Formula.conj (nonzeroTerm (Frame.fuel src.board)) (inBoard k src.board x)

def chargedLive (hx : Proof Δ (inBoard k b x)) : Proof Δ (inBoard k (debit b) x) :=
  replaceBound (Frame.debitWidth k b).symmEq (.refl _) hx

def execute (i : Term n) (old : Proof Δ (ready k cfg src))
    (ok : Proof Δ (allowed k src x)) : Proof Δ (ready k cfg (write k cfg src x i)) := by
  have board := Frame.paid (Proof.conjLeft ok)
  have pre := setBoard old board
  have hx := chargedLive (Proof.conjRight ok)
  have reserve := Reserve.pack (Reserve.changeControl (pair (charge src.board) (pointer src.board))
    (Reserve.unpack (Proof.conjRight pre)))
  exact .conjIntro (Numerals.replay i (.conjLeft pre) hx) (preserve i hx reserve)

def safe (k : Nat) (cfg : Header n) (src : Row n) :=
  Formula.conj (ready k cfg src) (Identity.state k src.log src.board)

def done (k : Nat) (cfg : Header n) (src dst : Row n) :=
  Formula.conj (safe k cfg dst) (appended k src.tape dst.tape)

def accept (ok : Proof Δ (allowed k src x))
    (out : Proof Δ (.eq R (encode (write k cfg src x i))))
    (old : Proof Δ (safe k cfg src)) : Proof Δ (done k cfg src (decode R)) := by
  have eq := decodeEq out
  have readyNow := execute i (Proof.conjLeft old) ok
  have state := Prefix.Check.afterDraw cfg.budget i (chargedLive (Proof.conjRight ok))
    (Prefix.Check.debitState (Proof.conjRight old))
  exact .conjIntro (.conjIntro (transfer eq readyNow) (Identity.matched eq state))
    (capture (act := .draw) (a := batchCode k (debit src.board) x i) (lastTape eq))

def standard (ok : Proof Δ (History.transition k cfg src (decode R) t))
    (old : Proof Δ (safe k cfg src)) : Proof Δ (done k cfg src (decode R)) :=
  .conjIntro (.conjIntro (History.next (.conjLeft old) ok) (Identity.next (.conjRight old) ok))
    (captureStep ok)

/-- A zero tag delegates the ticket to the original interpreter.
A positive tag requests a row at the specified base and index. -/
def ordinary (z : Term n) := pair .zero z
def request (x i : Term n) := pair .one (pair x i)

def guard (k : Nat) (a v z : Term n) :=
  Formula.conj (.imp (.eq (fst z) .zero)
    (commandGuard k (config a) (decode v) (raw (snd z)) (snd z)))
    (.imp (nonzeroTerm (fst z)) (allowed k (decode v) (fst (snd z))))

def update (k : Nat) (a v z : Term n) :=
  Term.ternary .ifZero (fst z) (.ternary (updateCode k) a v (snd z))
    (encode (write k (config a) (decode v) (fst (snd z)) (snd (snd z))))

def advanceWord (out : Proof Δ (.eq R (update k a v z)))
    (ok : Proof Δ (guard k a v z)) (old : Proof Δ (safe k (config a) (decode v))) :
    Proof Δ (done k (config a) (decode v) (decode R)) := by
  let A := Formula.eq (fst z) .zero
  let B := nonzeroTerm (fst z)
  refine Orient.split A ?_ ?_
  · have choice : Proof (A :: Δ) A := assumeEq
    have eq := (PRA.under A out).eqTrans ((mapThree .ifZero choice (.refl _) (.refl _)).eqTrans
      ((zeroBranch _ _).eqTrans (updateEq _ _ _ _)))
    exact standard (generatedStep eq (.impElim (.conjLeft (PRA.under A ok)) choice)) (PRA.under A old)
  · have choice : Proof (B :: Δ) B := .logical (.premise .zero)
    have eq := (PRA.under B out).eqTrans ((mapThree .ifZero
      (.impElim (zeroCases _) choice) (.refl _) (.refl _)).eqTrans (succBranch _ _ _))
    exact accept (.impElim (.conjRight (PRA.under B ok)) choice) eq (PRA.under B old)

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
