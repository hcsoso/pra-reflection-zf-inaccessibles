import TimeTravelZF.BoundaryTripleLegal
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

variable {cfg : Header n} {src dst : Row n}

namespace Insertion

open Generate Command
def issue (k : Nat) (cfg : Header n) (src : Row n) (x : Term n) :=
  let b := src.board
  row k cfg src (fst b) (parts b) (companions b) (charge b) (pointer b) x (level k (debit b) x)

def allowed (k : Nat) (src : Row n) (x : Term n) :=
  let b := src.board
  Formula.conj (nonzeroTerm (Frame.fuel b))
    (.conj (inBoard k (debit b) x) (Internal.lower (.numeral k) (level k (debit b) x)))

def allow (fuel : Proof Δ (nonzeroTerm (Frame.fuel src.board)))
    (inside : Proof Δ (Frame.inside k src.board x j)) :
    Proof Δ (allowed k src x) := by
  have ok := Frame.atDebit inside
  exact .conjIntro fuel (.conjIntro (.conjLeft (.conjRight ok))
    (extendBound (withinPrev (.conjLeft ok)) (.conjRight (.conjRight ok))))

def advance (old : Proof Δ (ready k cfg src)) (ok : Proof Δ (allowed k src x)) :
    Proof Δ (ready k cfg (issue k cfg src x)) := by
  have pos := Proof.conjRight ok
  exact step old (.conjIntro (Frame.paid (.conjLeft ok))
    (.conjIntro (.conjLeft pos) (.conjIntro (.conjRight pos)
      (.conjIntro (.refl _) (.conjIntro (.refl _) (.conjIntro (.refl _) (.conjIntro (.refl _)
        (.conjIntro (.refl _) (.conjIntro (.refl _) (.conjIntro (.refl _) (.conjIntro (.refl _)
        (.conjIntro (.refl _) (.conjIntro (.refl _) (.refl _))))))))))))))

def control (k : Nat) (N p b x a : Term n) :
    Proof Δ (.eq (controls (board k N p b x a)) (controls b)) :=
  (controlEq (afterEq _ _ _ _ _ _ _ _)).eqTrans
    ((controlEq (afterEq _ _ _ _ _ _ _ _)).eqTrans (controlEq (afterEq _ _ _ _ _ _ _ _)))

def spent (cfg : Header n) (ok : Proof Δ (allowed k src x)) :
    Proof Δ (Launch.SourceBudget.spent src.board (issue k cfg src x).board) := by
  let b := src.board
  have eq := (control (Δ := Δ) k cfg.budget src.log (debit b) x (level k (debit b) x)).eqTrans
    (controlEq (.refl (debit b)))
  exact .conjIntro ((Proof.impElim (zeroCases _) (.conjLeft ok)).eqTrans
    (mapOne .succ (leftField eq).symmEq)) (rightField eq)

def preserve (cfg : Header n) (x : Term n)
    (old : Proof Δ (ChoiceBatch.linked k cfg.budget src.log src.board y z u j i A B c C D)) :
    let dst := issue k cfg src x
    Proof Δ (ChoiceBatch.linked k cfg.budget dst.log dst.board y z u j i A B c C D) := by
  let N := cfg.budget
  let b := debit src.board
  let a := level k b x
  have one := (ChoiceBatch.unpack old).pay.add .zero a .zero (.binary (Machine.insertEdges k) b x)
  have two := one.add .one a .one (.binary (Machine.upperEdges k) (base k N src.log b x) a)
  exact (two.add .one a .one (.binary (Machine.upperEdges k) (firstRoof k N src.log b x a) a)).give
end Insertion
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
