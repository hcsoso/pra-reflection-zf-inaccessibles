import TimeTravelZF.CertificateSessionPrune

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
open Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
variable {n : Nat} {Δ : List (Formula n)} {slot : Slot 2}
variable {i j x y z : Term n}
set_option maxHeartbeats 600000
set_option pp.maxSteps 330

/-- Arithmetic independent of the scanned program, used at arbitrary indices
and table values. -/
def equations (i j t : Term n) :=
  Formula.conj (.eq (.unary tailP (.binary .nodeCode i j)) i)
    (.conj (.eq (.unary headP (.binary .nodeCode i j)) j)
    (.conj (.eq (.unary tailP .zero) .zero)
    (.conj (.eq (.unary .pred .zero) .zero)
    (.conj (.eq (.unary .pred (.unary .succ i)) i)
    (.conj (.eq (.binary (walk tailP) .zero t) t)
    (.conj (.eq (.binary (walk tailP) (.unary .succ j) t)
      (.unary tailP (.binary (walk tailP) j t)))
    (.conj (.eq (.binary .sub i .zero) i)
    (.conj (.eq (.binary .sub i (.unary .succ j)) (.unary .pred (.binary .sub i j)))
      (.eq (.ternary .readTable i t j)
        (.unary headP (.binary (walk tailP) (.binary .sub i (.unary .succ j)) t)))))))))))

def arithmetic (i j t : Term n) : Proof [] (equations i j t) :=
  .conjIntro (pairFields.tailNode _ _) (.conjIntro (pairFields.headNode _ _)
    (.conjIntro tailZero (.conjIntro predZero (.conjIntro (predSucc _)
    (.conjIntro (walkZero _ _) (.conjIntro (walkSucc _ _ _) (.conjIntro (subZero _)
    (.conjIntro (subSucc _ _) (readOpen _ _ _)))))))))

def schema : Formula 3 := equations (.var 0) (.var 1) (.var 2)
structure Room (s : Slot 2) : Prop where
  wide : 3 < s.arity
  bound : Slot.formulaPeak schema < s.arity

def atValues (room : Room slot) (i j t : Term n) : Procedure slot Δ (equations i j t) := by
  let σ : Fin 3 → Term n := Fin.cases i (Fin.cases j (Fin.cases t Fin.elim0))
  have p : Procedure slot Δ (schema.subst σ) := .fixed σ (arithmetic _ _ _) room.bound
  simp only [schema,equations,Formula.subst,Term.subst_ternary,Term.subst_binary,
    Term.subst_unary,Term.subst_zero,Term.subst] at p
  exact p

def first (f : Program 2) : ArithmeticRow Δ (.eq (.unary (table f) .zero) .zero) :=
  .eqTrans ⟨.equation (.recZero (.zero 0) (nodeCode.apply₂ (.proj 1) f) Fin.elim0),
    fun _ _ => trivial⟩ ⟨.equation (.zero Fin.elim0),fun _ _ => trivial⟩

def run (f : Program 2) (i : Term n) :
    ArithmeticRow Δ (.eq (.unary (course f) i) (.binary f i (.unary (table f) i))) := by
  let σ : Fin 1 → Term n := Fin.cases i Fin.elim0
  exact .binaryApp f (.project σ 0) (.refl (.app (table f) σ))

def next (f : Program 2) (i : Term n) :
    ArithmeticRow Δ (.eq (.unary (table f) (.unary .succ i))
      (.binary .nodeCode (.unary (table f) i) (.unary (course f) i))) := by
  let σ : Fin 2 → Term n := Fin.cases i (Fin.cases (.unary (table f) i) Fin.elim0)
  exact .eqTrans ⟨.equation (.recSucc (.zero 0) (nodeCode.apply₂ (.proj 1) f) Fin.elim0 i),
    fun _ _ => trivial⟩ (.binaryApp .nodeCode (.project σ 1) (run f i).symmEq)

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
