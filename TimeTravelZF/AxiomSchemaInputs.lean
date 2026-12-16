import TimeTravelZF.AxiomDispatch

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Ax
open Script.Scan Lowering ZF.Bisimulation


def renderer (j : Nat) := if j = 7 then separationCode else replacementCode
def extraSlots (j : Nat) := if j = 7 then 1 else 2
def proofP (j : Nat) := if j = 7 then Source.Family.separationProof else Source.replacementProof
def limit (j : Nat) (k : Term n) := Term.binary .add k (.numeral (extraSlots j))
def closed (j : Nat) (k a : Term n) := Term.binary closeCode k (.unary (renderer j) a)

def schemaEq (j : Nat) (lo : 7 ≤ j) (lt : j < 9) (k a : Term n) :
    Proof Δ (.eq (.unary axiomCode (joinCode j k a))
      (.ternary .ifZero (.binary scopedZF (limit j k) a) .zero (closed j k a))) := by
  let v := xs (joinCode j k a)
  have e := atTag (Δ := Δ) j lt (.binary .pairCode k a)
  have br : branch j = schema (renderer j) (extraSlots j) := by
    unfold branch renderer extraSlots
    rw [ite_eq_right (Nat.not_lt.mpr lo)]
    split <;> rfl
  rw [br] at e
  have p : Proof Δ (.eq (.app payload v) (.binary .pairCode k a)) :=
    (unaryComp headP (.proj 0) v (.equation (.proj 0 v))).eqTrans (pairFields.headNode _ _)
  have l := (unaryComp .leftCode _ v p).eqTrans (pairFields.left _ _)
  have r := (unaryComp .rightCode _ v p).eqTrans (pairFields.right _ _)
  have d := binaryComp .add _ _ v l (numeralEquation v (extraSlots j))
  exact e.eqTrans (ternaryComp .ifZero _ (.zero 1) _ v (binaryComp scopedZF _ _ v d r)
    (.equation (.zero v)) (binaryComp closeCode _ _ v l (unaryComp (renderer j) _ v r)))

/-- The body is checked at its declared parameter width with one
distinguished slot for separation and two for replacement. -/
structure SchemaRow (q : Program 3) (j : Nat) where
  derive : ∀ {m : Nat} {Γ : List (Formula m)} (d g k a : Term m),
    Proof Γ (inScope d g) → Proof Γ (fitsAt (limit j k) a) →
    Proof Γ (present g (negCode (closed j k a))) →
    Proof Γ (provesAt q (lowered (.binary (proofP j) (.binary .pairCode k a) g)) (translated g))

def schemaAt {q : Program 3} {j : Nat} (lo : 7 ≤ j) (lt : j < 9) (row : SchemaRow q j)
    {d g k a : Term n} (sc : Proof Δ (inScope d g))
    (live : Proof Δ (nonzeroTerm (.unary axiomCode (joinCode j k a))))
    (mem : Proof Δ (present g (negCode (.unary axiomCode (joinCode j k a))))) :
    Proof Δ (provesAt q (lowered (.binary compile (joinCode j k a) g)) (translated g)) := by
  have e := schemaEq (Δ := Δ) j lo lt k a
  have valid := needLive (liveEq e live)
  have code := e.eqTrans (passLive valid)
  have h := memTransport (.refl _) (mapTwo .nodeCode (.refl _) code.symmEq) mem
  exact transport (mapOne lowerCode (schemaBuild j lo lt _ _)) (.refl _)
    (row.derive d g k a sc valid h)

end TreeScan.Ax
end TimeTravelZF.Aux.Replay.Numeric.Internal
