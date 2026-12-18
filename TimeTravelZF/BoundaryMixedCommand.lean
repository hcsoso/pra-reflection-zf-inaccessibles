import TimeTravelZF.BoundaryTableReturnLaw
import TimeTravelZF.BoundaryTableRoofSafe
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

def issueState (cfg : Header n) (x : Term n) (old : Proof Δ (Identity.state k src.log src.board)) :
    let dst := Insertion.issue k cfg src x
    Proof Δ (Identity.state k dst.log dst.board) := by
  let b := debit src.board
  let a := level k b x
  let N := cfg.budget
  let t := Insertion.base k N src.log b x
  let v := Insertion.firstRoof k N src.log b x a
  have first := Identity.append N .zero a .zero (.binary (Machine.insertEdges k) b x)
    (Prefix.Check.debitState old)
  have second := Identity.append N .one a .one (.binary (Machine.upperEdges k) t a) first
  exact Identity.append N .one a .one (.binary (Machine.upperEdges k) v a) second

def acceptInsert (ok : Proof Δ (Insertion.allowed k src x))
    (out : Proof Δ (.eq R (encode (Insertion.issue k cfg src x))))
    (old : Proof Δ (safe k cfg src)) : Proof Δ (done k cfg src (decode R)) := by
  have eq := decodeEq out
  have next := Insertion.advance (.conjLeft old) ok
  have state := issueState (src := src) cfg x (Proof.conjRight old)
  exact .conjIntro (.conjIntro (transfer eq next) (Identity.matched eq state))
    (capture (act := .draw) (a := Insertion.batch x (level k (debit src.board) x)) (lastTape eq))

def delegate (z : Term n) := pair .zero z
def requestInsert (x : Term n) := pair .one x

def requestRoofs (i : Term n) := pair (.unary .succ .one) i

def guard (k : Nat) (a v z : Term n) :=
  Formula.conj (.imp (.eq (fst z) .zero) (Batch.guard k a v (snd z)))
    (.imp (nonzeroTerm (fst z))
      (.conj (.imp (.eq (.unary .pred (fst z)) .zero) (Insertion.allowed k (decode v) (snd z)))
        (.imp (nonzeroTerm (.unary .pred (fst z))) (nonzeroTerm (Frame.fuel (decode v).board)))))

def update (k : Nat) (a v z : Term n) :=
  Term.ternary .ifZero (fst z) (.ternary (Batch.machine k) a v (snd z))
    (.ternary .ifZero (.unary .pred (fst z))
      (encode (Insertion.issue k (config a) (decode v) (snd z)))
      (encode (Roofs.write k (config a) (decode v) (.unary .succ (snd z)))))

def splitPaid {G : Formula n}
    (out : Proof Δ (.eq R (update k a v z))) (ok : Proof Δ (guard k a v z))
    (choice : Proof Δ (nonzeroTerm (fst z)))
    (insertCase : ∀ {H : Formula n},
      Proof (H :: Δ) (Insertion.allowed k (decode v) (snd z)) →
      Proof (H :: Δ) (.eq R (encode (Insertion.issue k (config a) (decode v) (snd z)))) →
      Proof (H :: Δ) G)
    (roofCase : ∀ {H : Formula n},
      Proof (H :: Δ) (nonzeroTerm (Frame.fuel (decode v).board)) →
      Proof (H :: Δ) (.eq R (encode (Roofs.write k (config a) (decode v) (.unary .succ (snd z))))) →
      Proof (H :: Δ) G) : Proof Δ G := by
  have eq := out.eqTrans ((mapThree .ifZero
    (.impElim (zeroCases _) choice) (.refl _) (.refl _)).eqTrans (succBranch _ _ _))
  have data := Proof.impElim (.conjRight ok) choice
  let C := Formula.eq (.unary .pred (fst z)) .zero
  refine Orient.split C ?_ ?_
  · exact insertCase (.impElim (PRA.under C (.conjLeft data)) assumeEq)
      ((PRA.under C eq).eqTrans ((mapThree .ifZero assumeEq (.refl _) (.refl _)).eqTrans
        (zeroBranch _ _)))
  · have nz : Proof (C.neg :: Δ) C.neg := .logical (.premise .zero)
    exact roofCase (.impElim (PRA.under _ (.conjRight data)) nz)
      ((PRA.under _ eq).eqTrans ((mapThree .ifZero (.impElim (zeroCases _) nz)
        (.refl _) (.refl _)).eqTrans (succBranch _ _ _)))

def advanceWord (out : Proof Δ (.eq R (update k a v z)))
    (ok : Proof Δ (guard k a v z)) (old : Proof Δ (safe k (config a) (decode v))) :
    Proof Δ (done k (config a) (decode v) (decode R)) := by
  let A := Formula.eq (fst z) .zero
  let B := nonzeroTerm (fst z)
  refine Orient.split A ?_ ?_
  · have choice : Proof (A :: Δ) A := assumeEq
    have eq := (PRA.under A out).eqTrans ((mapThree .ifZero choice (.refl _) (.refl _)).eqTrans
      ((zeroBranch _ _).eqTrans (Batch.machineEq _ _ _ _)))
    exact Batch.advanceWord eq (.impElim (.conjLeft (PRA.under A ok)) choice) (PRA.under A old)
  · have choice : Proof (B :: Δ) B := .logical (.premise .zero)
    exact splitPaid (PRA.under B out) (PRA.under B ok) choice
      (fun h eq => acceptInsert h eq (PRA.under _ (PRA.under B old)))
      (fun h eq => Roofs.accept h eq (PRA.under _ (PRA.under B old)))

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
