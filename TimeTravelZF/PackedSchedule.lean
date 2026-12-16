import TimeTravelZF.PrefixBoard

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

open Arithmetic.Program.Batch

def tapeOf (z : Term n) := Term.unary .leftCode z
def boardOf (z : Term n) := Term.unary .leftCode (.unary .rightCode z)
def annotation (z : Term n) := Term.unary .rightCode (.unary .rightCode z)
def packed (t s a : Term n) := Term.binary .pairCode t (.binary .pairCode s a)

structure Components (Δ : List (Formula n)) (z t s a : Term n) where
  tape : Proof Δ (.eq (tapeOf z) t)
  state : Proof Δ (.eq (boardOf z) s)
  memory : Proof Δ (.eq (annotation z) a)

def componentsOf {z t s a : Term n} (h : Proof Δ (.eq z (packed t s a))) :
    Components Δ z t s a := by
  have tail := (mapOne .rightCode h).eqTrans (pairFields.right _ _)
  exact ⟨(mapOne .leftCode h).eqTrans (pairFields.left _ _),
    (mapOne .leftCode tail).eqTrans (pairFields.left _ _),
    (mapOne .rightCode tail).eqTrans (pairFields.right _ _)⟩

def initPacked (boot : Program 2) (N p : Term n) :
    Proof Δ (.eq (.binary (Numeric.init boot) N p)
      (packed .zero (.unary .succ (.unary seedCode N)) (.binary boot N p))) := by
  let xs : Fin 2 → Term n := Fin.cases N (Fin.cases p Fin.elim0)
  have hn : Proof Δ (.eq (.app (.proj 0) xs) N) := .equation (.proj 0 xs)
  exact binaryComp .pairCode (.zero 2) _ xs (.equation (.zero xs))
    (binaryComp .pairCode _ boot xs (unaryComp .succ _ xs (unaryComp seedCode _ xs hn)) (.refl _))

def updatePacked (N z o : Term n) : Proof Δ (.eq (.ternary Numeric.update N z o)
    (packed (.binary Batch.extend (tapeOf z) (tapeOf o))
      (.ternary runBlock N (boardOf z) (tapeOf o)) (.unary .rightCode o))) := by
  let xs : Fin 3 → Term n := Fin.cases N (Fin.cases z (Fin.cases o Fin.elim0))
  have hn : Proof Δ (.eq (.app (.proj 0) xs) N) := .equation (.proj 0 xs)
  have hz : Proof Δ (.eq (.app (.proj 1) xs) z) := .equation (.proj 1 xs)
  have ho : Proof Δ (.eq (.app (.proj 2) xs) o) := .equation (.proj 2 xs)
  have hb := unaryComp .leftCode _ xs ho
  have hs := unaryComp .leftCode _ xs (unaryComp .rightCode _ xs hz)
  exact binaryComp .pairCode _ _ xs
    (binaryComp Batch.extend _ _ xs (unaryComp .leftCode _ xs hz) hb)
    (binaryComp .pairCode _ _ xs (ternaryComp runBlock _ _ _ xs hn hs hb)
      (unaryComp .rightCode _ xs ho))

def advancePacked (emit : Program 3) (N p z : Term n) :
    let o := Term.ternary emit N p z
    Proof Δ (.eq (.ternary (Numeric.advance emit) N p z)
      (packed (.binary Batch.extend (tapeOf z) (tapeOf o))
        (.ternary runBlock N (boardOf z) (tapeOf o)) (.unary .rightCode o))) := by
  let xs : Fin 3 → Term n := Fin.cases N (Fin.cases p (Fin.cases z Fin.elim0))
  exact (ternaryComp Numeric.update (.proj 0) (.proj 2) emit xs
    (.equation (.proj 0 xs)) (.equation (.proj 2 xs)) (.refl _)).eqTrans (updatePacked _ _ _)

namespace Driver
variable (c : Driver)

def output (p i : Term n) := Term.ternary c.emit (c.budget p) p (c.stage p i)
def batch (p i : Term n) := tapeOf (c.output p i)
def blockState (p i : Term n) :=
  Term.ternary runBlock (c.budget p) (boardOf (c.stage p i)) (c.batch p i)

def startParts (p : Term n) :
    Components Δ (c.seed p) .zero (.unary .succ (.unary seedCode (c.budget p)))
      (.binary c.boot (c.budget p) p) :=
  componentsOf (initPacked c.boot _ _)

def stepParts (p i : Term n) :
    Components Δ (c.update p i) (.binary Batch.extend (tapeOf (c.stage p i)) (c.batch p i))
      (c.blockState p i) (.unary .rightCode (c.output p i)) :=
  componentsOf (advancePacked c.emit _ _ _)

end Driver

end TimeTravelZF.Aux.Replay.Numeric.Internal
