import TimeTravelZF.EqualityGate

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

open Arithmetic.Program.Batch

def tapeTest (bound : Program 1) (extra : Program 4) : Program 4 :=
  let N := succ.apply₁ (bound.apply₁ (.proj 0 : Program 4))
  let i : Program 4 := .proj 1
  let z : Program 4 := .proj 2
  let t := leftCode.apply₁ z
  let len := Lists.size.apply₁ t
  let board := leftCode.apply₁ (rightCode.apply₁ z)
  gate (rebuild.apply₂ len t) t
    (gate (add.apply₂ i (sub.apply₂ len i)) len
      (gate (.proj 3) (historyOf.apply₁ (rebuild.apply₂ i t))
        (gate (replayP.apply₂ (historyOf.apply₁ t) N) board extra)))

def inputs (p i z h : Term n) : Fin 4 → Term n :=
  Fin.cases p (Fin.cases i (Fin.cases z (Fin.cases h Fin.elim0)))

def extraCheck (extra : Program 4) (p i z h : Term n) :=
  Formula.eq (.app extra (inputs p i z h)) .one

structure Tested (Δ : List (Formula n)) (extra : Program 4) (N p i z h : Term n) where
  frame : TapeFrame Δ N i z h
  more : Proof Δ (extraCheck extra p i z h)

structure TestRules (Δ : List (Formula n)) (bound : Program 1)
    (extra : Program 4) (p i z h : Term n) where
  intro : Tested Δ extra (.unary .succ (.unary bound p)) p i z h →
    Proof Δ (extraCheck (tapeTest bound extra) p i z h)
  elim : Proof Δ (extraCheck (tapeTest bound extra) p i z h) →
    Tested Δ extra (.unary .succ (.unary bound p)) p i z h

def testRules (bound : Program 1) (extra : Program 4) (p i z h : Term n) :
    TestRules Δ bound extra p i z h := by
  let xs := inputs p i z h
  have hp : Proof Δ (.eq (.app (.proj 0) xs) p) := .equation (.proj 0 xs)
  have hi : Proof Δ (.eq (.app (.proj 1) xs) i) := .equation (.proj 1 xs)
  have hz : Proof Δ (.eq (.app (.proj 2) xs) z) := .equation (.proj 2 xs)
  have hh : Proof Δ (.eq (.app (.proj 3) xs) h) := .equation (.proj 3 xs)
  have hn := unaryComp .succ _ xs (unaryComp bound _ xs hp)
  have ht := unaryComp .leftCode _ xs hz
  have len := unaryComp Lists.size _ xs ht
  have full := binaryComp rebuild _ _ xs len ht
  have le := binaryComp .add _ _ xs hi (binaryComp .sub _ _ xs len hi)
  have hist := unaryComp historyOf _ xs (binaryComp rebuild _ _ xs hi ht)
  have replay := binaryComp replayP _ _ xs (unaryComp historyOf _ xs ht) hn
  have board := unaryComp .leftCode _ xs (unaryComp .rightCode _ xs hz)
  constructor
  · intro a
    exact gateIntro full ht a.frame.valid (gateIntro le len a.frame.bound
      (gateIntro hh hist a.frame.past (gateIntro replay board a.frame.board a.more)))
  · intro ok
    have a := gateElim full ht ok
    have b := gateElim le len (Proof.conjRight a)
    have c := gateElim hh hist (Proof.conjRight b)
    have d := gateElim replay board (Proof.conjRight c)
    exact ⟨⟨.conjLeft a, .conjLeft b, .conjLeft c, .conjLeft d⟩, .conjRight d⟩

end TimeTravelZF.Aux.Replay.Numeric.Internal
