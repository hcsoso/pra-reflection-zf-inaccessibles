import TimeTravelZF.EmptyReplay
import TimeTravelZF.ClosedProof

/-! The frame check sees the actual packed stage and the actual history.
A separate numerical certificate may be recomputed from p and i. The
equations below expose both recursions to an open proof of preservation. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA Stopping

structure Driver where
  bound : Program 1
  boot : Program 2
  emit : Program 3
  test : Program 4

namespace Driver
variable (c : Driver) {n : Nat} {Δ : List (Formula n)}

def moves := Numeric.schedule c.boot c.emit
def budget (p : Term n) := Term.unary .succ (.unary c.bound p)
def stage (p i : Term n) := stageTerm c.boot c.emit i (c.budget p) p
def past (p i : Term n) := historyTerm i (c.budget p) p .nodeCode c.moves
def check (p i z h : Term n) := Term.app c.test
  (Fin.cases p (Fin.cases i (Fin.cases z (Fin.cases h Fin.elim0))))

def invariant : Program 2 :=
  let p : Program 2 := .proj 0
  let i : Program 2 := .proj 1
  let N := succ.apply₁ (c.bound.apply₁ p)
  let z := (stagesCode c.boot c.emit).apply₃ i N p
  let h := (history .nodeCode c.moves).apply₃ i N p
  .comp c.test (.cons p (.cons i (.cons z (.cons h .nil))))

def data := zfData boardMoves.legal c.invariant c.bound c.moves

def expose (p i z h : Term n) (hz : Proof Δ (.eq (c.stage p i) z))
    (hh : Proof Δ (.eq (c.past p i) h)) :
    Proof Δ (.eq (.binary c.invariant p i) (c.check p i z h)) := by
  let xs : Fin 2 → Term n := Fin.cases p (Fin.cases i Fin.elim0)
  let N := succ.apply₁ (c.bound.apply₁ (.proj 0 : Program 2))
  let st := stagesCode c.boot c.emit
  let hist := history .nodeCode c.moves
  let gs : Arguments 2 4 := .cons (.proj 0) (.cons (.proj 1)
    (.cons (st.apply₃ (.proj 1) N (.proj 0)) (.cons (hist.apply₃ (.proj 1) N (.proj 0)) .nil)))
  have hp : Proof Δ (.eq (.app (.proj 0) xs) p) := .equation (.proj 0 xs)
  have hi : Proof Δ (.eq (.app (.proj 1) xs) i) := .equation (.proj 1 xs)
  have hn : Proof Δ (.eq (.app N xs) (c.budget p)) :=
    unaryComp .succ _ xs (unaryComp c.bound _ xs hp)
  refine Proof.replaceArgs (f := c.test) (xs := argumentTerms xs gs)
    (ys := Fin.cases p (Fin.cases i (Fin.cases z (Fin.cases h Fin.elim0))))
    (.equation (.comp _ gs xs)) ?_
  intro j
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun k => Fin.elim0 k)))) j
  · exact hp
  · exact hi
  · exact (ternaryComp st _ _ _ xs hi hn hp).eqTrans hz
  · exact (ternaryComp hist _ _ _ xs hi hn hp).eqTrans hh

def seed (p : Term n) := Term.binary (Numeric.init c.boot) (c.budget p) p
def update (p i : Term n) :=
  Term.ternary (Numeric.advance c.emit) (c.budget p) p (c.stage p i)
def append (p i : Term n) := Term.binary .nodeCode (c.past p i)
  (.binary Batch.readMove (.unary .leftCode (c.update p i)) i)

def atZero (p : Term n) :
    Proof Δ (.eq (.binary c.invariant p .zero) (c.check p .zero (c.seed p) .zero)) :=
  c.expose p .zero _ _ (initialEquation c.boot c.emit _ _) (historyBase _ _ _ _)

def nextHistory (p i : Term n) :
    Proof Δ (.eq (c.past p (.unary .succ i)) (c.append p i)) := by
  let z := c.stage p (.unary .succ i)
  let u := c.update p i
  have hz : Proof Δ (.eq z u) := successorEquation c.boot c.emit i (c.budget p) p
  have left : Proof Δ (.eq (.unary .leftCode z) (.unary .leftCode u)) := by
    refine Proof.replaceArgs (f := .leftCode) (xs := Fin.cases z Fin.elim0)
      (ys := Fin.cases u Fin.elim0) (.refl _) ?_
    intro j
    refine Fin.cases ?_ (fun k => Fin.elim0 k) j
    exact hz
  let read := fun v => Term.binary Batch.readMove (.unary .leftCode v) i
  have mv : Proof Δ (.eq (read z) (read u)) := by
    refine Proof.replaceArgs (f := Batch.readMove)
      (xs := Fin.cases (.unary .leftCode z) (Fin.cases i Fin.elim0))
      (ys := Fin.cases (.unary .leftCode u) (Fin.cases i Fin.elim0)) (.refl _) ?_
    intro j
    refine Fin.cases ?_ (Fin.cases ?_ (fun k => Fin.elim0 k)) j
    · exact left
    · exact .refl _
  refine Proof.replaceArgs (f := .nodeCode)
    (xs := Fin.cases (c.past p i) (Fin.cases (read z) Fin.elim0))
    (ys := Fin.cases (c.past p i) (Fin.cases (read u) Fin.elim0))
    (historyRead c.boot c.emit i (c.budget p) p .nodeCode) ?_
  intro j
  refine Fin.cases ?_ (Fin.cases ?_ (fun k => Fin.elim0 k)) j
  · exact .refl _
  · exact mv

def atStep (p i : Term n) :
    Proof Δ (.eq (.binary c.invariant p (.unary .succ i))
      (c.check p (.unary .succ i) (c.update p i) (c.append p i))) :=
  c.expose p _ _ _ (successorEquation c.boot c.emit i _ _) (c.nextHistory p i)

end Driver
end TimeTravelZF.Aux.Replay.Numeric.Internal
