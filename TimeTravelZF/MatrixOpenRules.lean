import TimeTravelZF.MatrixReopening

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Compare
open Script.Scan Lowering Single ZF.Bisimulation

variable {q : Program 3} {x y a b g d l r : Term n}

structure BinderPaths (q : Program 3) extends Paths q where
  witness : Includes witnessRule q
  instancePath : Includes Inst.rule q

def binderPaths (extra : Program 3) : BinderPaths (checker extra) :=
  ⟨paths extra,logicalMore (.first .here),freshMore (.first .here)⟩

variable {xs : Fin 2 → Term n} {u v p f : Program 2} {i : Term n}

def openRule (h : BinderPaths q) (body : Proof Δ (.eq (.app u xs) a))
    (slot : Proof Δ (.eq (.app v xs) i)) (ctx : Proof Δ (.eq (.app f xs) g))
    (mem : Proof Δ (present g (Inst.denied a)))
    (prev : Proof Δ (rawAt q (.app p xs) (deniedCtx (Inst.result a i) g))) :
    Proof Δ (rawAt q (.app (Source.Clause.openP u v f p) xs) g) := by
  have e := buildCell 1 (fixedEq 7 (binaryComp .pairCode _ _ xs body slot)) ctx
    (.refl (.app p xs)) (numeralEquation xs 0)
  have out := (mapOne lowerCode e).eqTrans
    (Inst.lowerInstance (l := .app p xs) (.conjLeft (recover prev)))
  exact transport out (.refl _) (Inst.derive h.cuts h.clashes h.instancePath mem prev)

def witness (h : BinderPaths q) (body : Proof Δ (.eq (.app u xs) a))
    (ctx : Proof Δ (.eq (.app f xs) g)) (mem : Proof Δ (present g (tagTerm 10 a)))
    (lift : Proof Δ (.eq (imageOf Commute.targetLift g) b))
    (prev : Proof Δ (rawAt q (.app p xs) (push a b))) :
    Proof Δ (rawAt q (.app (Source.Matrix.witnessP u f p) xs) g) := by
  have e := buildCell 1 (fixedEq 6 body) ctx (.refl (.app p xs)) (numeralEquation xs 0)
  exact transport ((mapOne lowerCode e).eqTrans (lowerWitness _ _ _)) (.refl _)
    (witnessIntro h.witness mem (transport (.refl _) (mapTwo .nodeCode (.refl _) lift) prev))

end TreeScan.Compare
end TimeTravelZF.Aux.Replay.Numeric.Internal
