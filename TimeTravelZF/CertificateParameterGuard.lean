import TimeTravelZF.CertificateParameterCongruence

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter
open Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n m : Nat} {Δ Γ : List (Formula n)} {A B : Formula n} {x y z : Term n}
variable {L : HistoryInduction.Language}

/-- Bundling the safety invariant makes transports along equal formulas
preserve the evidence even for opaque index equalities. -/
structure ArithmeticRow (Δ : List (Formula n)) (A : Formula n) where
  raw : Proof Δ A
  valid : ∀ d, 3 < d → Slot.safe d raw

namespace ArithmeticRow
def logical (h : Derivation Δ A) : ArithmeticRow Δ A := ⟨.logical h,fun _ _ => trivial⟩
def refl (t : Term n) : ArithmeticRow Δ (.eq t t) := ⟨.refl t,fun _ _ => trivial⟩
def symmEq (h : ArithmeticRow Δ (.eq x y)) : ArithmeticRow Δ (.eq y x) :=
  ⟨h.raw.symmEq,fun d lt => (Slot.safeSymm d _).mpr (h.valid d lt)⟩
def eqTrans (h : ArithmeticRow Δ (.eq x y)) (r : ArithmeticRow Δ (.eq y z)) :
    ArithmeticRow Δ (.eq x z) :=
  ⟨h.raw.eqTrans r.raw,fun d lt => (Slot.safeTrans d _ _).mpr ⟨r.valid d lt,h.valid d lt⟩⟩
def under (B : Formula n) (h : ArithmeticRow Δ A) : ArithmeticRow (B :: Δ) A :=
  ⟨PRA.under B h.raw,fun d lt => (Slot.safeUnder d _ _).mpr (h.valid d lt)⟩
def impIntro (h : ArithmeticRow (A :: Δ) B) : ArithmeticRow Δ (.imp A B) :=
  ⟨.impIntro h.raw,h.valid⟩
def impElim (h : ArithmeticRow Δ (.imp A B)) (r : ArithmeticRow Δ A) : ArithmeticRow Δ B :=
  ⟨.impElim h.raw r.raw,fun d lt => ⟨h.valid d lt,r.valid d lt⟩⟩
def conjIntro (h : ArithmeticRow Δ A) (r : ArithmeticRow Δ B) : ArithmeticRow Δ (.conj A B) :=
  ⟨.conjIntro h.raw r.raw,fun d lt => ⟨h.valid d lt,r.valid d lt⟩⟩
def conjLeft (h : ArithmeticRow Δ (.conj A B)) : ArithmeticRow Δ A := ⟨.conjLeft h.raw,h.valid⟩
def conjRight (h : ArithmeticRow Δ (.conj A B)) : ArithmeticRow Δ B := ⟨.conjRight h.raw,h.valid⟩
def absurd (h : ArithmeticRow Δ .falsum) : ArithmeticRow Δ A := ⟨.absurd h.raw,h.valid⟩
def peirce : ArithmeticRow Δ (.imp (.imp (.imp A B) A) A) :=
  ⟨.peirce,fun _ _ => trivial⟩
def allIntro {C : Formula (n+1)} (r : ArithmeticRow (Δ.map Formula.weaken) C) :
    ArithmeticRow Δ (.all C) := ⟨.allIntro r.raw,r.valid⟩
def allElim {C : Formula (n+1)} (t : Term n) (h : ArithmeticRow Δ (.all C)) :
    ArithmeticRow Δ (C.instantiate t) := ⟨.allElim t h.raw,h.valid⟩
def exIntro {C : Formula (n+1)} (t : Term n) (h : ArithmeticRow Δ (C.instantiate t)) :
    ArithmeticRow Δ (.ex C) := ⟨.exIntro t h.raw,h.valid⟩
def exElim {C : Formula (n+1)} (h : ArithmeticRow Δ (.ex C))
    (r : ArithmeticRow (C :: Δ.map Formula.weaken) A.weaken) : ArithmeticRow Δ A :=
  ⟨.exElim h.raw r.raw,fun d lt => ⟨h.valid d lt,r.valid d lt⟩⟩

def binary (f : Program 2) {a b : Term n} (p : ArithmeticRow Δ (.eq x y))
    (q : ArithmeticRow Δ (.eq a b)) : ArithmeticRow Δ (.eq (.binary f x a) (.binary f y b)) :=
  ⟨mapTwo f p.raw q.raw,fun d lt => Slot.mapTwoSafe f (p.valid d lt) (q.valid d lt)⟩

end ArithmeticRow

structure InductionRow (L : HistoryInduction.Language) (Δ : List (Formula n)) (A : Formula n) where
  raw : HistoryInduction.Proof L Δ A
  valid : ∀ d, 3 < d → Slot.safeTI d raw

namespace InductionRow
def arithmetic (h : ArithmeticRow Δ A) : InductionRow L Δ A := ⟨.arithmetic h.raw,h.valid⟩
def ti (D : HistoryInduction.Family n) : InductionRow L Δ (HistoryInduction.instanceFor L D) :=
  ⟨.ti D,fun _ _ => trivial⟩
def mp (h : InductionRow L Δ (.imp A B)) (r : InductionRow L Δ A) : InductionRow L Δ B :=
  ⟨.mp h.raw r.raw,fun d lt => ⟨h.valid d lt,r.valid d lt⟩⟩
def impIntro (h : InductionRow L (A :: Δ) B) : InductionRow L Δ (.imp A B) :=
  ⟨.impIntro h.raw,h.valid⟩
def allIntro {C : Formula (n+1)} (r : InductionRow L (Δ.map Formula.weaken) C) :
    InductionRow L Δ (.all C) := ⟨.allIntro r.raw,r.valid⟩
end InductionRow
end TimeTravelZF.Arithmetic.Certificate.Parameter
