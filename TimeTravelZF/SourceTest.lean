import TimeTravelZF.TapeTest

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace Driver

variable (c : Driver)

/-- The annotation test may inspect the whole packed stage. It does not
need access to the separately scheduled history. -/
def withAnnotation (ann : Program 3) : Driver :=
  { c with test := tapeTest c.bound (ann.apply₃ (.proj 0) (.proj 1) (.proj 2)) }

def annotated (ann : Program 3) (p i z : Term n) :=
  Formula.eq (.ternary ann p i z) .one

def annotationEq (ann : Program 3) (p i z h : Term n) : Proof Δ
    (.eq (.app (ann.apply₃ (.proj 0) (.proj 1) (.proj 2)) (inputs p i z h))
      (.ternary ann p i z)) := by
  let xs := inputs p i z h
  exact ternaryComp ann (.proj 0) (.proj 1) (.proj 2) xs
    (.equation (.proj 0 xs)) (.equation (.proj 1 xs)) (.equation (.proj 2 xs))

def certify (ann : Program 3) (p i z h : Term n)
    (t : TapeFrame Δ (c.budget p) i z h) (ok : Proof Δ (annotated ann p i z)) :
    Proof Δ (.eq ((c.withAnnotation ann).check p i z h) .one) :=
  (testRules c.bound (ann.apply₃ (.proj 0) (.proj 1) (.proj 2)) p i z h).intro
    ⟨t, (annotationEq ann p i z h).eqTrans ok⟩

structure Certified (Δ : List (Formula n)) (ann : Program 3) (p i : Term n) where
  tape : TapeFrame Δ (c.budget p) i (c.stage p i) (c.past p i)
  annotation : Proof Δ (annotated ann p i (c.stage p i))

def decode (ann : Program 3) (p i : Term n)
    (ok : Proof Δ ((c.withAnnotation ann).verified p i)) : c.Certified Δ ann p i := by
  have a := (testRules c.bound (ann.apply₃ (.proj 0) (.proj 1) (.proj 2))
    p i (c.stage p i) (c.past p i)).elim ok
  exact ⟨a.frame, (annotationEq ann _ _ _ _).symmEq.eqTrans a.more⟩

structure BlockProof (Δ : List (Formula n)) (ann : Program 3) (p i : Term n) where
  out : c.Emission Δ p i
  next : Proof Δ (annotated ann p (.unary .succ i) (c.update p i))

structure AnnotationProof (ann : Program 3) where
  start : Proof c.initialContext (annotated ann (.var 0) .zero (c.seed (.var 0)))
  step : c.Certified (c.withAnnotation ann).stepContext ann (.var 1) (.var 0) →
    c.BlockProof (c.withAnnotation ann).stepContext ann (.var 1) (.var 0)

def certificate (ann : Program 3) (d : c.AnnotationProof ann) :
    (c.withAnnotation ann).BatchCertificate where
  initial := c.certify ann _ _ _ _ (c.startTape _) d.start
  recoverTape := fun h => (c.decode ann _ _ h).tape
  emitBlock := fun h =>
    let out := (d.step (c.decode ann _ _ h)).out
    ⟨out.valid, out.moves, out.succeeds⟩
  maintain := fun h t => c.certify ann _ _ _ _ t (d.step (c.decode ann _ _ h)).next

end Driver

def sourceDriver := source (.zero 4)

def sourceTest (ann : Program 3) :=
  tapeTest sourceDriver.bound (ann.apply₃ (.proj 0) (.proj 1) (.proj 2))

def annotatedPrefixes (ann : Program 3) (d : sourceDriver.AnnotationProof ann) :
    Proof [] (source (sourceTest ann)).data.allFrames :=
  batchPrefixes (sourceTest ann) (sourceDriver.certificate ann d)

def annotatedConsistency (ann : Program 3) (d : sourceDriver.AnnotationProof ann) :
    Stopping.WithStop (Stopping.onHistories boardMoves.legal) Stopping.conZF :=
  batchConsistency (sourceTest ann) (sourceDriver.certificate ann d)

end TimeTravelZF.Aux.Replay.Numeric.Internal
