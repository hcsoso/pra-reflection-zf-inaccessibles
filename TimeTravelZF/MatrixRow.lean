import TimeTravelZF.MatrixImport

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Compare
open Script.Scan Lowering Single ZF.Bisimulation

variable {q : Program 3} {x y a b g d l r : Term n}

def Instances (q : Program 3) := ∀ {m : Nat} {Γ : List (Formula m)} (d x y a : Term m),
  Proof Γ (fitsAt (.unary .succ d) a) →
  Proof Γ (Internal.lower d (.unary .succ x)) →
  Proof Γ (Internal.lower d (.unary .succ y)) →
  Proof Γ (certified q x y (inst a x) (inst a y))

def normalizedSubstitution (path : Includes (Keep.rule 3) q) (instances : Instances q)
    (make : Program 3) : Constructor 2 make (normalized q) where
  derive := by
    intro m Γ p d g t a b x s sc live ok
    have h := inputs (.numeral 2) p d g t sc live
    have matrix := instances d (firstParam p) (leftScript p) (rightScript p) h.body h.left h.right
    exact (normalizedEq q (.binary .nodeCode (.numeral 2) p) d g _ _).eqTrans
      (replace path p g h.sub matrix)

def checker (extra : Program 3) := Close.checker (eitherP (Keep.rule 3) extra)

def assemble {extra : Program 3} (schemas : Raise.Proofs (checker extra))
    (instances : Instances (checker extra)) : rows (checker extra) :=
  Raise.assemble (extra := eitherP (Keep.rule 3) extra) schemas
    (normalizedSubstitution (Close.more (.first .here)) instances _)

end TreeScan.Compare
end TimeTravelZF.Aux.Replay.Numeric.Internal
