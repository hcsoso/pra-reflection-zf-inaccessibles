import TimeTravelZF.BoundaryChunkProof
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n : Nat} {Δ : List (Formula n)}
variable {N h s i p t a b : Term n}

open Zero.PR

def row (g : Program 3) (N p i : Term n) := Term.ternary g i N p
def tapeAt (g : Program 3) (N p i : Term n) := Term.unary .rightCode (row g N p i)

def baseRow (start : Program 2) (next f : Program 3) (N p : Term n) :
    Proof Δ (.eq (row (iterate start next f) N p .zero) (.binary start N p)) := by
  let xs : Fin 2 → Term n := Fin.cases N (Fin.cases p Fin.elim0)
  exact .equation (.recZero start
    (next.apply₃ (.proj 2) (.proj 1) (f.apply₃ (.proj 2) (.proj 3) (.proj 0))) xs)

def stepRow (start : Program 2) (next f : Program 3) (N p i : Term n) :
    Proof Δ (.eq (row (iterate start next f) N p (.unary .succ i))
      (.ternary next N (row (iterate start next f) N p i) (.ternary f N p i))) := by
  let xs : Fin 2 → Term n := Fin.cases N (Fin.cases p Fin.elim0)
  let zs : Fin 4 → Term n := Fin.cases i (Fin.cases (row (iterate start next f) N p i) xs)
  let call := f.apply₃ (.proj 2 : Program 4) (.proj 3) (.proj 0)
  let op := next.apply₃ (.proj 2) (.proj 1) call
  have recEq : Proof Δ (.eq (row (iterate start next f) N p (.unary .succ i)) (.app op zs)) :=
    .equation (.recSucc start op xs i)
  exact recEq.eqTrans (ternaryComp next (.proj 2) (.proj 1) call zs
    (.equation (.proj 2 zs)) (.equation (.proj 1 zs))
    (ternaryComp f (.proj 2) (.proj 3) (.proj 0) zs (.equation (.proj 2 zs))
      (.equation (.proj 3 zs)) (.equation (.proj 0 zs))))

def previous (s : Term n) := Term.unary .leftCode s

def combineEq (op : Program 3) (emit : Program 2) (N s m : Term n) :
    Proof Δ (.eq (.ternary (compose op Batch.extend emit) N s m)
      (.binary .pairCode (.ternary op N (previous s) m)
        (.binary Batch.extend (.unary .rightCode s)
          (.binary emit (.unary .pred (previous s)) m)))) := by
  let xs : Fin 3 → Term n := Fin.cases N (Fin.cases s (Fin.cases m Fin.elim0))
  have hs : Proof Δ (.eq (.app (.proj 1) xs) s) := .equation (.proj 1 xs)
  have hm : Proof Δ (.eq (.app (.proj 2) xs) m) := .equation (.proj 2 xs)
  have st := unaryComp .leftCode _ xs hs
  have code := binaryComp emit _ _ xs (unaryComp .pred _ xs st) hm
  exact binaryComp .pairCode _ _ xs
    (ternaryComp op (.proj 0) _ _ xs (.equation (.proj 0 xs)) st hm)
    (binaryComp Batch.extend _ _ xs (unaryComp .rightCode _ xs hs) code)

def seedMove (l : List Birth) (N p : Term n) :=
  Term.binary .nodeCode .zero (.binary (fixedBatch l.reverse) N p)

def beginEq (seed : Program 1) (l : List Birth) (N p : Term n) :
    Proof Δ (.eq (.binary (beginWith seed l) N p)
      (.binary .pairCode (.unary .succ (.unary seed N))
        (.binary .nodeCode (seedMove l N p) .zero))) := by
  let xs : Fin 2 → Term n := Fin.cases N (Fin.cases p Fin.elim0)
  have nil := numeralEquation (Δ := Δ) xs 0
  exact binaryComp .pairCode _ _ xs
    (unaryComp .succ _ xs (unaryComp seed (.proj 0) xs (.equation (.proj 0 xs))))
    (binaryComp .nodeCode _ _ xs (binaryComp .nodeCode _ (fixedBatch l.reverse) xs nil (.refl _)) nil)

def extractEq (g : Program 3) (N p i : Term n) :
    Proof Δ (.eq (.ternary (extract g) (.unary .succ N) p i)
      (.binary Batch.readMove (tapeAt g N p (.unary .succ i)) i)) := by
  let xs : Fin 3 → Term n := Fin.cases (.unary .succ N) (Fin.cases p (Fin.cases i Fin.elim0))
  have hi : Proof Δ (.eq (.app (.proj 2) xs) i) := .equation (.proj 2 xs)
  have hn : Proof Δ (.eq (.app (.proj 0) xs) (.unary .succ N)) := .equation (.proj 0 xs)
  have eq := ternaryComp g _ _ (.proj 1) xs (unaryComp .succ _ xs hi)
    ((unaryComp .pred _ xs hn).eqTrans (predSucc _)) (.equation (.proj 1 xs))
  exact binaryComp Batch.readMove _ _ xs (unaryComp .rightCode _ xs eq) hi

def snocEq (t m : Term n) :
    Proof Δ (.eq (.binary snocCode t m) (.binary .nodeCode m t)) := by
  let xs : Fin 2 → Term n := Fin.cases t (Fin.cases m Fin.elim0)
  exact binaryComp .nodeCode (.proj 1) (.proj 0) xs (.equation (.proj 1 xs)) (.equation (.proj 0 xs))

end TimeTravelZF.Inaccessible.Deduction
