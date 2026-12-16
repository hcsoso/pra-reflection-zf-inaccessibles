import TimeTravelZF.CommuteContext

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan
open Script.Scan Lowering

def witnessChild : Program 2 :=
  nodeCode.apply₂ (.proj 0) ((imageP Commute.targetLift).apply₁ (.proj 1))

def witnessRule := unaryRule 6 (fixed 10 (.proj 0)) witnessChild

def witnessIntro {q : Program 3} (path : Includes witnessRule q) {a g l : Term n}
    (mem : Proof Δ (present g (tagTerm 10 a)))
    (ok : Proof Δ (provesAt q l (push a (imageOf Commute.targetLift g)))) :
    Proof Δ (provesAt q (unaryCell 6 a g l) g) := by
  let xs : Fin 2 → Term n := Fin.cases a (Fin.cases g Fin.elim0)
  have x : Proof Δ (.eq (.app (.proj 0) xs) a) := .equation (.proj 0 xs)
  have y : Proof Δ (.eq (.app (.proj 1) xs) g) := .equation (.proj 1 xs)
  exact unaryIntro (a := a) path (fixedEq 10 x)
    (binaryComp .nodeCode _ _ xs x (unaryComp (imageP Commute.targetLift) _ xs y)) mem ok

def normalizedWitness {q : Program 3} (path : Includes witnessRule q) (make : Program 3) :
    Constructor 7 make (normalized q) where
  derive := by
    intro m Γ p d g t a b x s scope live ok
    have input := witnessInput (q := q) (.numeral 7) p d g t a b scope live ok
    have ctx := mapTwo .nodeCode (Proof.refl (rendered (firstParam p))) (Commute.liftContext scope)
    have out := (mapOne lowerCode (sourceUnaryEq (Δ := Γ) 6 (firstParam p) g (hd a))).eqTrans
      (lowerWitness _ _ _)
    exact (normalizedEq q (.binary .nodeCode (.numeral 7) p) d g _ _).eqTrans
      (transport out (.refl _) (witnessIntro path (.conjLeft input)
        (transport (.refl _) ctx.symmEq (.conjRight input))))

def withWitness (extra : Program 3) := logical (eitherP witnessRule extra)

structure AfterWitness (extra : Program 3) where
  reflexive : Constructor 1 (.zero 3) (normalized (withWitness extra))
  substitution : Constructor 2 (.zero 3) (normalized (withWitness extra))
  axiomRow : Constructor 3 (.zero 3) (normalized (withWitness extra))
  fresh : Constructor 4 (.zero 3) (normalized (withWitness extra))
  instanceRow : Constructor 8 (.zero 3) (normalized (withWitness extra))

def witnessRows {extra : Program 3} (more : AfterWitness extra) : rows (withWitness extra) :=
  completeRows (extra := eitherP witnessRule extra)
    ⟨more.reflexive,more.substitution,more.axiomRow,more.fresh,
      normalizedWitness (logicalMore (.first .here)) _,more.instanceRow⟩

end TreeScan
end TimeTravelZF.Aux.Replay.Numeric.Internal
