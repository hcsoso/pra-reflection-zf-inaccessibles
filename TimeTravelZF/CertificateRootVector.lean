import TimeTravelZF.CertificateClaimGenerator

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.RootCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y a b : Term n}


def step := nodeCode.apply₂
  (nodeCode.apply₂ (.zero 3) (sub.apply₂ (.proj 2) (succ.apply₁ (.proj 0)))) (.proj 1)
def arguments := Program.recNat (.zero 1) step

theorem vectorEq (m w : Nat) (h : m ≤ w) :
    arguments.eval (two m w) =
      vector (fun i : Fin m => node 0 (i.val + (w-m))) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change step.eval (three m (arguments.eval (two m w)) w) = _
    simp only [step,app₂,app₁,eval_nodeCode,eval_sub,
      project,first₃,second₃,last₃,vector,Fin.val_zero,Nat.zero_add]
    rw [ih (Nat.le_of_succ_le h)]
    refine congrArg (node _) (congrArg vector (funext fun i => congrArg (node 0) ?_))
    simp only [Fin.val_succ]
    omega

def application (m p w : Term n) := appCode m p (.binary arguments m w)

theorem applicationEval (ρ : Fin n → Nat) (m p w : Term n) {q : Nat} (f : Program q) (d : Nat)
    (hm : Pattern.eval ρ m = q) (hp : Pattern.eval ρ p = program f)
    (hw : Pattern.eval ρ w = q+d) :
    Pattern.eval ρ (application m p w) = term (Pattern.up (.app f Term.var) d) := by
  have e : Pattern.eval ρ (.binary arguments m w) =
      arguments.eval (two (Pattern.eval ρ m) (Pattern.eval ρ w)) := rfl
  rw [hm,hw,vectorEq _ _ (Nat.le_add_right _ _),Nat.add_sub_cancel_left] at e
  simp only [application,appCode,Pattern.consEval,e,hm,hp]
  rfl

variable {i : Term n}
def advance (i w : Term n) :
    Proof Δ (.eq (.binary arguments (.unary .succ i) w)
      (cons (cons .zero (.binary .sub w (.unary .succ i))) (.binary arguments i w))) := by
  let xs : Fin 3 → Term n := Fin.cases i (Fin.cases (.binary arguments i w) (Fin.cases w Fin.elim0))
  exact (recStep i w (.zero 1) step).eqTrans (pairAt (pairAt (.equation (.zero xs))
    (binaryComp .sub _ _ xs (.equation (.proj 2 xs))
      (unaryComp .succ _ xs (.equation (.proj 0 xs))))) (.equation (.proj 1 xs)))

def other (h : Proof Δ (lower w (.unary .succ i))) :
    Proof Δ (lower w (.unary .succ (.binary .sub w (.unary .succ i)))) := by
  let j := Term.binary .sub w (.unary .succ i)
  exact withinOf ((succAdd j i).eqTrans ((mapOne .succ (addComm j i)).eqTrans
    ((succAdd i j).symmEq.eqTrans h)))

def vectorOk (w i : Term n) :
    Proof Δ (.imp (lower w i) (argsOk w (.binary arguments i w) i)) := by
  let A := Formula.imp (lower (rise w) (.var 0))
    (argsOk (rise w) (.binary arguments (.var 0) (rise w)) (.var 0))
  have h : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.eq _ _)) ?_ ?_
    · simp only [A,lower,argsOk,counted,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_unary,dropRise,Term.subst,Fin.cases_zero]
      refine .impIntro ?_
      let xs : Fin 1 → Term n := Fin.cases w Fin.elim0
      exact (mapOne .rightCode (mapTwo (scan Expression.step)
        ((recBase w (.zero 1) step).eqTrans (.equation (.zero xs))) (.refl w))).eqTrans (nilArgs _)
    · simp only [A,lower,argsOk,counted,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_unary,stepRise,Term.subst,Fin.cases_zero]
      refine .impIntro (.impIntro ?_)
      exact (mapOne .rightCode (mapTwo (scan Expression.step) (advance _ _) (.refl _))).eqTrans
        (consArgs (variableOk (other (.logical (.premise .zero))))
          (.impElim (.logical (.premise (.succ .zero))) (withinPrev (.logical (.premise .zero)))))
  simpa only [A,lower,argsOk,counted,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_unary,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

def widthBound (w : Term n) (d : Nat) : Proof Δ (lower (Pattern.width w d) w) := by
  match d with
  | 0 => exact withinSelf _
  | d+1 => exact withinNext (widthBound w d)

def applyOk (h : Proof Δ (symbolOk w x)) (d : Nat) :
    Proof Δ (expression (Pattern.width w d) (application w x (Pattern.width w d))) :=
  applicationOk h ((vectorOk _ _).impElim (widthBound _ _))

end TimeTravelZF.Arithmetic.Certificate.RootCode