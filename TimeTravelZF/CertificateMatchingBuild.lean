import TimeTravelZF.CertificateMatchingRebuild

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ClaimCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y a b d i : Term n}

namespace Matching
open Template (Row)
open TreeScan.Travel.Inputs (Test.termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {g p j k : Term n}
set_option maxHeartbeats 1500000


open TreeScan
open Path.ArithmeticRead (directValid)
open Path (fromEnv packed component componentOk)
open AnswerCode.Route.Service (numeralStep)
variable {t z f : Term n}

namespace Rebuild
variable {q : Term n}

def baseInput := input (.var (n := 7) 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)
def stepInput := additional (.var (n := 9) 0) (.var 1) (.var 2) (.var 3) (.var 4)
  (.var 5) (.var 6) (.var 7) (.var 8)

def baseRow := beginRow (show Proof [baseInput] baseInput from .logical (.premise .zero))
def stepRow := nextRow (show Proof [stepInput] stepInput from .logical (.premise .zero))

def machine := Program.recNat baseRow.programOf stepRow.programOf

def params (w g f y a k p : Term n) : Fin 7 → Term n :=
  Fin.cases w (Fin.cases g (Fin.cases f (Fin.cases y (Fin.cases a (slots k p)))))

def build (j w g f y a k p : Term n) :=
  Term.app machine (Fin.cases j (params w g f y a k p))

theorem subBuild {m : Nat} (σ : Fin n → Term m) :
    (build j w g f y a k p).subst σ =
    build (j.subst σ) (w.subst σ) (g.subst σ) (f.subst σ) (y.subst σ)
      (a.subst σ) (k.subst σ) (p.subst σ) := by
  unfold build
  rw [Term.subst]
  congr 1
  funext l
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
    (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i)))))))) l
  all_goals rfl

end Rebuild

end Matching
end TimeTravelZF.Arithmetic.Certificate.ClaimCode