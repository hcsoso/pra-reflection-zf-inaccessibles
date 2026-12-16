import TimeTravelZF.AxiomSchemaInputs

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Ax
open Script.Scan Lowering ZF.Bisimulation


def FixedPaths (q : Program 3) := ∀ j, j < 7 → Includes (ClosedUse.rule (leaf j)) q

structure Schemas (q : Program 3) where
  separation : SchemaRow q 7
  replacement : SchemaRow q 8

def verify {q : Program 3} (paths : FixedPaths q) (schemas : Schemas q)
    {p d g : Term n} (sc : Proof Δ (inScope d g)) (live : Proof Δ (nonzeroTerm (.unary axiomCode p)))
    (mem : Proof Δ (present g (negCode (.unary axiomCode p)))) :
    Proof Δ (provesAt q (lowered (.binary compile p g)) (translated g)) := by
  refine byAxiom live ?_
  intro j lt
  refine .impIntro ?_
  let E := Formula.eq p (tagTerm j (tl p))
  have e : Proof (E :: Δ) E := assumeEq
  have l := liveEq (mapOne axiomCode e) (PRA.under _ live)
  have m := memTransport (.refl _) (mapTwo .nodeCode (.refl _) (mapOne axiomCode e.symmEq))
    (PRA.under _ mem)
  refine transport (mapOne lowerCode (mapTwo compile e (.refl g))) (.refl _) ?_
  by_cases small : j < 7
  · exact fixedRow j small (paths j small) l m
  · have lo : 7 ≤ j := by omega
    have row : SchemaRow q j := by
      by_cases eq : j = 7
      · rw [eq]
        exact schemas.separation
      · rw [show j = 8 by omega]
        exact schemas.replacement
    have v := syntaxPair (Δ := E :: Δ) j (tl p)
    have z := mapOne axiomCode v
    exact transport (mapOne lowerCode (mapTwo compile v (.refl g))) (.refl _)
      (schemaAt lo lt row (PRA.under _ sc) (liveEq z l)
        (memTransport (.refl _) (mapTwo .nodeCode (.refl _) z.symmEq) m))

def normalizedAxiom {q : Program 3} (paths : FixedPaths q) (schemas : Schemas q) (make : Program 3) :
    Constructor 3 make (normalized q) where
  derive := by
    intro m Γ p d g t a b x s sc live ok
    have h := facts (.numeral 3) p d g t live
    exact (normalizedEq q (.binary .nodeCode (.numeral 3) p) d g _ _).eqTrans
      (verify paths schemas sc (.conjLeft h) (.conjRight h))

def includeBooks (extra : Program 3) : Nat → Program 3
  | 0 => extra
  | j+1 => eitherP (ClosedUse.rule (leaf j)) (includeBooks extra j)

def path (extra : Program 3) (m j : Nat) (lt : j < m) :
    Includes (ClosedUse.rule (leaf j)) (includeBooks extra m) := by
  match m with
  | 0 => exact False.elim (by omega)
  | m+1 =>
    by_cases e : j = m
    · rw [e]; exact .first .here
    · exact .second (path extra m j (by omega))

def withBooks (extra : Program 3) := withReflexivity (includeBooks extra 7)

def more {p extra : Program 3} (h : Includes p extra) (m : Nat) :
    Includes p (includeBooks extra m) := by
  induction m with
  | zero => exact h
  | succ m ih => exact .second ih

def remaining {p extra : Program 3} (h : Includes p extra) : Includes p (withBooks extra) :=
  diagonalMore (more h 7)

def assemble {extra : Program 3} (schemas : Schemas (withBooks extra))
    (substitution : Constructor 2 (.zero 3) (normalized (withBooks extra))) :
    rows (withBooks extra) :=
  reflexivityRows (extra := includeBooks extra 7)
    ⟨substitution,normalizedAxiom (fun j lt => diagonalMore (path extra 7 j lt)) schemas _⟩

end TreeScan.Ax
end TimeTravelZF.Aux.Replay.Numeric.Internal
