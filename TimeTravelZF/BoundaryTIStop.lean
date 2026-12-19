import TimeTravelZF.BoundaryTISchedule
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
open Deduction Deduction.Permanent Deduction.Permanent.Merge.Reserve.History
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c N p t h : Term n}

namespace Schedule
open HistoryInduction (Family member more progressive nonempty)
set_option maxHeartbeats 600000

def progress (k : Nat) (f : Program 3) :
    Proof [(failure k f).neg] (progressive (language k) (family f)) := by
  refine .allIntro (.impIntro ?_)
  let M := member (language k) (family f)
  let Γ := [M,(failure k f).neg.weaken]
  have now : Proof Γ M := .logical (.premise .zero)
  refine .exElim (.conjRight now) ?_
  let E : Formula 4 := .eq (.var 1) (tapeOf f (.var 2) (.var 3) (.var 0))
  let Ξ := E :: Γ.map Formula.weaken
  have eq : Proof Ξ E := .logical (.premise .zero)
  let i : Term 4 := .unary .succ (.var 0)
  let t := tapeOf f (n := 4) (.var 2) (.var 3) i
  have no : Proof Ξ (failure k f).neg.weaken.weaken := .logical (.premise (.succ (.succ .zero)))
  have ok := allowed (Δ := Ξ) k f (.var 2) (.var 3) i (by
    simp only [accepted,tapeOf,historyTerm,failure,game,GameCode.accepts,rise,
      Formula.weaken,Formula.neg,Formula.rename,Term.rename_unary,
      Term.rename_binary,Term.rename_ternary,Term.rename_one,Term.rename,Fin.cases_zero] at no ⊢
    exact no)
  have ext : Proof Ξ (.eq (.binary Inaccessible.proper (.var 1) t) .one) :=
    (mapTwo Inaccessible.proper eq (.refl _)).eqTrans (properNext f _ _ _)
  refine .exIntro t ?_
  simp only [Formula.instantiate,member,language,family,tapeOf,historyTerm,
      Formula.rename,Formula.subst,Term.rename_unary,
      Term.rename_binary,Term.rename_ternary,Term.rename_one,Term.subst_binary,Term.subst_unary,
      Term.subst_ternary,Term.subst_one,Term.rename,Term.subst,Fin.cases_zero,Fin.cases_succ]
  exact .conjIntro ext (.conjIntro ok (occurrence f (.var 2) (.var 3) i))

def terminate (k : Nat) (f : Program 3) :
    HistoryInduction.Proof (language k) [] (stop (game k) f) := by
  refine .allIntro (.allIntro ?_)
  change HistoryInduction.Proof (language k) [] (failure k f)
  refine .mp (.arithmetic (.peirce (B := .falsum))) (.impIntro ?_)
  have bad := HistoryInduction.refute (language k) (family f)
    (.arithmetic (initial k f)) (.arithmetic (progress k f))
  exact .mp (.arithmetic (.impIntro (.absurd (.logical (.premise .zero))))) bad

end Schedule

end TimeTravelZF.Inaccessible.Induction
