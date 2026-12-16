import TimeTravelZF.InstFrames

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan
open Script.Scan Lowering

def normalizedInstance {q : Program 3} (cuts : Includes cutRule q)
    (clashes : Includes clashRule q) (instances : Includes Inst.rule q) (make : Program 3) :
    Constructor 8 make (normalized q) where
  derive := by
    intro m Γ p d g t a b x s sc live ok
    have h := Inst.inputs (q := q) (.numeral 8) p d g t a b sc live ok
    have child := Proof.conjRight h
    have out := (mapOne lowerCode (Inst.sourceEq (Δ := Γ) (firstParam p) (leftScript p)
      g (hd a))).eqTrans (Inst.lowerInstance (l := hd a) (Proof.conjLeft (recover child)))
    exact (normalizedEq q (.binary .nodeCode (.numeral 8) p) d g _ _).eqTrans
      (transport out (.refl _) (Inst.derive cuts clashes instances (.conjLeft h) child))

def withInstance (extra : Program 3) := withFresh (eitherP Inst.rule extra)

def instanceMore {p extra : Program 3} (h : Includes p extra) : Includes p (withInstance extra) :=
  freshMore (.second h)

structure AfterInstance (extra : Program 3) where
  reflexive : Constructor 1 (.zero 3) (normalized (withInstance extra))
  substitution : Constructor 2 (.zero 3) (normalized (withInstance extra))
  axiomRow : Constructor 3 (.zero 3) (normalized (withInstance extra))

def instanceRows {extra : Program 3} (more : AfterInstance extra) : rows (withInstance extra) :=
  freshRows (extra := eitherP Inst.rule extra)
    ⟨more.reflexive,more.substitution,more.axiomRow,
      normalizedInstance (logicalCut _) (logicalClash _) (freshMore (.first .here)) _⟩

end TreeScan
end TimeTravelZF.Aux.Replay.Numeric.Internal
