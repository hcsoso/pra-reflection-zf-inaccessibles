import TimeTravelZF.LowerCases

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan
open Script.Scan

/-- Certify the normalized address at each stack row. The compiler still
stores the original address so its parent can read the source fields. -/
def normalized (q : Program 3) : Program 3 :=
  (structural q).apply₃ (.proj 0) (lowerCode.apply₁ (.proj 1)) (.proj 2)

def normalizedEq (q : Program 3) (s d g a b : Term n) :
    Proof Δ (.eq (.ternary (normalized q) (frame s d g) a b)
      (.binary (checkAt q) (lowered a) (translated g))) := by
  let xs := input (frame s d g) a b
  have i : Proof Δ (.eq (.app (.proj 0) xs) (frame s d g)) := .equation (.proj 0 xs)
  have raw : Proof Δ (.eq (.app (.proj 1) xs) a) := .equation (.proj 1 xs)
  have w : Proof Δ (.eq (.app (.proj 2) xs) b) := .equation (.proj 2 xs)
  exact (ternaryComp (structural q) _ _ _ xs i (unaryComp lowerCode _ xs raw) w).eqTrans
    (structuralEq _ _ _ _ _ _)

def readNormalized {q : Program 3} {s d g a b : Term n} (scope : Proof Δ (inScope d g))
    (row : Proof Δ (.eq (.ternary (guarded (normalized q)) (frame s d g) a b) .one)) :
    Proof Δ (provesAt q (lowered a) (translated g)) :=
  (normalizedEq q s d g a b).symmEq.eqTrans (guardElim _ scope row)

def normalizedClash {q : Program 3} (path : Includes clashRule q) (make : Program 3) :
    Constructor 0 make (normalized q) where
  derive := by
    intro m Γ p d g t a b x s scope live ok
    have h := clashBranch (.numeral 0) p d g t live
    have e := sourceClashEq (Δ := Γ) p g
    have same := (mapOne lowerCode e).eqTrans ((lowerLeaf _ _).eqTrans e.symmEq)
    exact (normalizedEq q (.binary .nodeCode (.numeral 0) p) d g _ _).eqTrans
      (transport same (.refl _) (fromClash path h))

def normalizedCut {q : Program 3} (path : Includes cutRule q) (make : Program 3) :
    Constructor 10 make (normalized q) where
  derive := by
    intro m Γ p d g t a b x s scope live ok
    have facts := cutFacts (.numeral 10) p d g t live
    have frames : Proof Γ (checked (guarded (normalized q)) (cutStack p d g t) a b) :=
      (mapThree (check (guarded (normalized q))) (Proof.conjRight facts).symmEq
        (.refl a) (.refl b)).eqTrans ok
    have first := Script.Scan.pop (guarded (normalized q)) frames
    have second := Script.Scan.pop (guarded (normalized q)) first.rest
    have pos := liveEq (Proof.conjLeft facts).symmEq (.succNotZero .zero)
    have neg := liveEq (negScope d (firstParam p)).symmEq pos
    have left := readNormalized (scopeCons pos scope) first.row
    have right := readNormalized (scopeCons neg scope) second.row
    have out := (mapOne lowerCode (sourceCutEq (Δ := Γ) p g (hd a) (hd (tl a)))).eqTrans
      (lowerCut _ _ _ _)
    exact (normalizedEq q (.binary .nodeCode (.numeral 10) p) d g _ _).eqTrans
      (transport out (.refl _) (cutContexts path left right))

/-- No double-negation alternative is required in the target scan. -/
def normalizedDouble {q : Program 3} (cuts : Includes cutRule q)
    (clashes : Includes clashRule q) (make : Program 3) : Constructor 9 make (normalized q) where
  derive := by
    intro m Γ p d g t a b x s scope live ok
    have facts := doubleFacts (.numeral 9) p d g t live
    have frames : Proof Γ (checked (guarded (normalized q)) (doubleStack p d g t) a b) :=
      (mapThree (check (guarded (normalized q))) (Proof.conjRight facts).symmEq
        (.refl a) (.refl b)).eqTrans ok
    have first := Script.Scan.pop (guarded (normalized q)) frames
    have mem := Proof.conjLeft facts
    have pos := liveEq (negScope d (firstParam p))
      (liveEq (negScope d (negCode (firstParam p))) (memberScope scope mem))
    have left := readNormalized (scopeCons pos scope) first.row
    have target := memTransport (.refl _) (renderTwice (firstParam p)).symmEq (translateMember mem)
    have context := imageCons (Δ := Γ) (Source.render ZF.Bisimulation.templates) (firstParam p) g
    have out := (mapOne lowerCode (sourceUnaryEq (Δ := Γ) 5 (firstParam p) g (hd a))).eqTrans
      (lowerNeg _ _ _)
    exact (normalizedEq q (.binary .nodeCode (.numeral 9) p) d g _ _).eqTrans
      (transport out (.refl _) (lowerDoubleIntro cuts clashes target
        (transport (.refl _) context.symmEq left)))

end TreeScan
end TimeTravelZF.Aux.Replay.Numeric.Internal
