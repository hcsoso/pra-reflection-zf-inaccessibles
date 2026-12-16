import TimeTravelZF.DiagonalTree

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan
open Script.Scan Lowering

namespace Diag
structure Paths (q : Program 3) where
  cuts : Includes cutRule q
  clashes : Includes clashRule q
  instances : Includes Inst.rule q
  diagonal : Includes (ClosedUse.rule Source.diagonalLeaf) q

def derive {q : Program 3} (paths : Paths q) {i g : Term n}
    (mem : Proof Δ (present g (target i))) :
    Proof Δ (provesAt q (rebuilt i g (ClosedUse.raw Source.diagonalLeaf)) g) := by
  let v := deniedCtx bad g
  let t := target i
  let h := push t v
  have m := memTransport (.refl (push bad g)) (quoteBad (Δ := Δ)) (presentHead _ _)
  have pos := ClosedUse.intro Source.diagonalLeaf paths.diagonal m
  have leaf := clash paths.clashes (presentTail (tagTerm 8 t) (presentHead (Δ := Δ) t v))
    (presentHead (tagTerm 8 t) h)
  have child := (Inst.childEq (Δ := Δ) body i h).eqTrans
    (mapTwo .nodeCode (mapTwo .nodeCode (.refl _) (instantiated i)) (.refl _))
  have first := Inst.intro paths.instances (Inst.principalEq body i h) child
    (presentTail t (presentHead (tagTerm 8 bad) g)) (presentHead t v) leaf
  have second := clash paths.clashes
    (presentTail (tagTerm 8 t) (presentTail (tagTerm 8 bad) mem)) (presentHead (tagTerm 8 t) v)
  exact cut paths.cuts pos (cut paths.cuts first second)

def facts (k p d g t : Term n)
    (live : Proof Δ (nonzeroTerm (.binary (checkerBranches 1) (atFrame k p d g) t))) :
    Proof Δ (present (translated g) (target p)) := by
  let xs : Fin 2 → Term n := Fin.cases (atFrame k p d g) (Fin.cases t Fin.elim0)
  have a := paramEq (Δ := Δ) k p d g t
  have c := gammaEq (Δ := Δ) k p d g t
  have e := fixedEq 2 (fixedEq 0 (binaryComp .pairCode _ _ xs a a))
  have tail := unaryComp .succ (.proj 1) xs (Δ := Δ) (.equation (.proj 1 xs))
  have gate := guardValue (binaryComp .contextMember _ _ xs c e) tail
  have mem := Proof.conjLeft (guardFacts (liveEq gate live))
  exact memTransport (.refl _) (renderNeg _).symmEq (translateMember mem)

end Diag

def normalizedReflexivity {q : Program 3} (paths : Diag.Paths q) (make : Program 3) :
    Constructor 1 make (normalized q) where
  derive := by
    intro m Γ p d g t a b x s sc live ok
    have mem := Diag.facts (.numeral 1) p d g t live
    have out := (mapOne lowerCode (Diag.reflexivityEq (Δ := Γ) p g)).eqTrans (Diag.lowerTree _ _ _)
    exact (normalizedEq q (.binary .nodeCode (.numeral 1) p) d g _ _).eqTrans
      (transport out (.refl _) (Diag.derive paths mem))

def withReflexivity (extra : Program 3) :=
  withInstance (eitherP (ClosedUse.rule Source.diagonalLeaf) extra)

def diagonalPaths (extra : Program 3) : Diag.Paths (withReflexivity extra) :=
  ⟨logicalCut _,logicalClash _,freshMore (.first .here),instanceMore (.first .here)⟩

def diagonalMore {p extra : Program 3} (h : Includes p extra) : Includes p (withReflexivity extra) :=
  instanceMore (.second h)

structure AfterReflexivity (extra : Program 3) where
  substitution : Constructor 2 (.zero 3) (normalized (withReflexivity extra))
  axiomRow : Constructor 3 (.zero 3) (normalized (withReflexivity extra))

def reflexivityRows {extra : Program 3} (more : AfterReflexivity extra) : rows (withReflexivity extra) :=
  instanceRows (extra := eitherP (ClosedUse.rule Source.diagonalLeaf) extra)
    ⟨normalizedReflexivity (diagonalPaths extra) _,more.substitution,more.axiomRow⟩

end TreeScan
end TimeTravelZF.Aux.Replay.Numeric.Internal
