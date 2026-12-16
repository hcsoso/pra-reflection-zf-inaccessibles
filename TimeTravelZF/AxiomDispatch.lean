import TimeTravelZF.AxiomTags

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Ax
open Script.Scan Lowering ZF.Bisimulation


def builder (j : Nat) : Program 2 :=
  if j < 7 then Source.fixedBranch (book j) (bookOk j)
  else if j = 7 then Source.schema Source.Family.separationProof else Source.schema Source.replacementProof

def compile := Source.axiomsP Source.Family.separationProof Source.replacementProof

def compileEq (p g : Term n) :
    Proof Δ (.eq (.binary compile p g)
      (.binary (Script.Scan.dispatch builder 9 tagProgram) (frame p .zero .zero) g)) := by
  let v : Fin 2 → Term n := Fin.cases p (Fin.cases g Fin.elim0)
  have a : Proof Δ (.eq (.app (.proj 0) v) p) := .equation (.proj 0 v)
  have z : Proof Δ (.eq (.app (.zero 2) v) .zero) := .equation (.zero v)
  exact binaryComp (Script.Scan.dispatch builder 9 tagProgram) _ (.proj 1) v
    (frameBuild a z z) (.equation (.proj 1 v))

def buildAt (j : Nat) (lt : j < 9) (u g : Term n) :
    Proof Δ (.eq (.binary compile (tagTerm j u) g)
      (.binary (builder j) (frame (tagTerm j u) .zero .zero) g)) := by
  let f := frame (tagTerm j u) .zero .zero
  let v : Fin 2 → Term n := Fin.cases f (Fin.cases g Fin.elim0)
  have l := pairFields.left (Γ := Δ) (tagTerm j u) (.binary .pairCode .zero .zero)
  have e := (tagOpen f g).eqTrans ((mapOne .leftCode (mapOne .pred l)).eqTrans (headEq _ _))
  exact (compileEq _ _).eqTrans (Script.Scan.selected 9 builder tagProgram v lt e)

def leaf (j : Nat) := Source.axiomLeaf (book j) (bookOk j)

def fixedBuild (j : Nat) (lt : j < 7) (u g : Term n) :
    Proof Δ (.eq (lowered (.binary compile (tagTerm j u) g))
      (ClosedUse.cell (leaf j) (translated g))) := by
  have e := buildAt (Δ := Δ) j (by omega) u g
  rw [builder,ite_eq_left lt] at e
  exact (mapOne lowerCode e).eqTrans (ClosedUse.lowerUse (leaf j) _ _)

def fixedRow {q : Program 3} (j : Nat) (lt : j < 7)
    (path : Includes (ClosedUse.rule (leaf j)) q) {u g : Term n}
    (live : Proof Δ (nonzeroTerm (.unary axiomCode (tagTerm j u))))
    (mem : Proof Δ (present g (negCode (.unary axiomCode (tagTerm j u))))) :
    Proof Δ (provesAt q (lowered (.binary compile (tagTerm j u) g)) (translated g)) := by
  have e := mapTwo .nodeCode (Proof.refl (.numeral 2)) (fixedEqn j lt live)
  have h := translateMember (memTransport (.refl _) e.symmEq mem)
  have v := memTransport (.refl _) (negative (book j).formula) h
  exact transport (fixedBuild j lt u g) (.refl _) (ClosedUse.intro (leaf j) path v)

def schemaBuild (j : Nat) (lo : 7 ≤ j) (lt : j < 9) (u g : Term n) :
    Proof Δ (.eq (.binary compile (tagTerm j u) g)
      (.binary (if j = 7 then Source.Family.separationProof else Source.replacementProof) u g)) := by
  have e := buildAt (Δ := Δ) j lt u g
  rw [builder,ite_eq_right (Nat.not_lt.mpr lo),← apply_ite Source.schema] at e
  let v : Fin 2 → Term n := Fin.cases (frame (tagTerm j u) .zero .zero) (Fin.cases g Fin.elim0)
  exact e.eqTrans (binaryComp _ Source.param (.proj 1) v
    (paramEq (.numeral j) u .zero .zero g) (.equation (.proj 1 v)))

end TreeScan.Ax
end TimeTravelZF.Aux.Replay.Numeric.Internal
