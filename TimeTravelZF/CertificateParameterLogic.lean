import TimeTravelZF.CertificateParameterGuard

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter
open Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n m : Nat} {Δ Γ : List (Formula n)} {A B : Formula n} {x y z : Term n}
variable {L : HistoryInduction.Language}

namespace InductionRow
def pair (l : InductionRow L Δ A) (r : InductionRow L Δ B) : InductionRow L Δ (.conj A B) :=
  .mp (.mp (.arithmetic (.impIntro (.impIntro (.conjIntro
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))) l) r

def left (h : InductionRow L Δ (.conj A B)) : InductionRow L Δ A :=
  .mp (.arithmetic (.impIntro (.conjLeft (.logical (.premise .zero))))) h

def right (h : InductionRow L Δ (.conj A B)) : InductionRow L Δ B :=
  .mp (.arithmetic (.impIntro (.conjRight (.logical (.premise .zero))))) h

def allElim {C : Formula (n+1)} (t : Term n) (h : InductionRow L Δ (.all C)) :
    InductionRow L Δ (C.instantiate t) :=
  .mp (.arithmetic (.impIntro (.allElim t (.logical (.premise .zero))))) h

def exIntro {C : Formula (n+1)} (t : Term n) (h : InductionRow L Δ (C.instantiate t)) :
    InductionRow L Δ (.ex C) :=
  .mp (.arithmetic (.impIntro (.exIntro t (.logical (.premise .zero))))) h

def exElim {C : Formula (n+1)} (h : InductionRow L Δ (.ex C))
    (body : InductionRow L (C :: Δ.map Formula.weaken) A.weaken) : InductionRow L Δ A := by
  let F := Formula.imp C A.weaken
  have all : InductionRow L Δ (.all F) := .allIntro (.impIntro body)
  have use : ArithmeticRow Δ (.imp (.all F) (.imp (.ex C) A)) := by
    refine .impIntro (.impIntro (.exElim (.logical (.premise .zero)) ?_))
    have d : ArithmeticRow (C :: (Formula.ex C :: Formula.all F :: Δ).map Formula.weaken) (Formula.all F).weaken :=
      .logical (.premise (.succ (.succ .zero)))
    have e := ArithmeticRow.allElim (.var 0) d
    change ArithmeticRow _ ((F.rename (Fin.cases 0 (fun i => i.succ.succ))).instantiate (.var 0)) at e
    rw [Formula.open_fresh] at e
    exact .impElim e (.logical (.premise .zero))
  exact .mp (.mp (.arithmetic use) all) h


open HistoryInduction
variable (g : Language) (F : Family n)

def incompatible {Δ : List (Formula n)} :
    ArithmeticRow Δ (.imp (progressive g F) (.imp (maximal g F) .falsum)) := by
  refine .impIntro (.impIntro (.exElim (.logical (.premise .zero)) ?_))
  let M := member g F
  let E := more g F
  let Γ := M.conj E.neg :: (maximal g F :: progressive g F :: Δ).map Formula.weaken
  have datum : ArithmeticRow Γ (M.conj E.neg) := .logical (.premise .zero)
  have allSteps : ArithmeticRow Γ (Formula.all (M.imp E)).weaken :=
    .logical (.premise (.succ (.succ .zero)))
  have step : ArithmeticRow Γ (M.imp E) := by
    have h := ArithmeticRow.allElim (.var 0) allSteps
    change ArithmeticRow Γ (((M.imp E).rename
      (Fin.cases 0 (fun i ↦ i.succ.succ))).instantiate (.var 0)) at h
    rw [Formula.open_fresh] at h
    exact h
  exact .impElim (.conjRight datum) (.impElim step (.conjLeft datum))

/-- Specialize history maximality only to the family used by the local proofs. -/
def refute {Δ : List (Formula n)}
    (initial : InductionRow g Δ (nonempty g F)) (next : InductionRow g Δ (progressive g F)) :
    InductionRow g Δ .falsum :=
  .mp (.mp (.arithmetic (incompatible g F)) next) (.mp (.ti F) initial)


end InductionRow
end TimeTravelZF.Arithmetic.Certificate.Parameter
