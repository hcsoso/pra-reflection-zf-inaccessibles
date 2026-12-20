import TimeTravelZF.CertificateRootVector

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.RootCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y a b : Term n}



def guardP := ifOne (.proj 0 : Program 3) (.proj 1) (.proj 2)
def guardTerm (x a b : Term n) := Term.ternary guardP x a b

def yes (a b : Term n) (h : Proof Δ (.eq x .one)) :
    Proof Δ (.eq (guardTerm x a b) a) := by
  let xs : Fin 3 → Term n := Fin.cases x (Fin.cases a (Fin.cases b Fin.elim0))
  exact TreeScan.Orient.selectYes (v := .proj 2)
    ((Proof.equation (.proj 0 xs)).eqTrans h) (.equation (.proj 1 xs))

def no (a b : Term n) (h : Proof Δ (Formula.eq x .one).neg) :
    Proof Δ (.eq (guardTerm x a b) b) := by
  let xs : Fin 3 → Term n := Fin.cases x (Fin.cases a (Fin.cases b Fin.elim0))
  have e : Proof Δ (Formula.eq (.app (.proj 0) xs) .one).neg :=
    .impIntro (.impElim (PRA.under _ h)
      ((Proof.equation (.proj 0 xs)).symmEq.eqTrans (.logical (.premise .zero))))
  exact TreeScan.Orient.selectNo (u := .proj 1) (v := .proj 2) e (.equation (.proj 2 xs))

theorem guarded (ρ : Fin n → Nat) (a b : Term n) (h : Pattern.eval ρ x = 1) :
    Pattern.eval ρ (guardTerm x a b) = Pattern.eval ρ a := by
  change guardP.eval (three (Pattern.eval ρ x) (Pattern.eval ρ a) (Pattern.eval ρ b)) = _
  rw [guardP,eval_ifOne,project,first₃,h,ite_eq_left rfl]
  rfl

def root (w x : Term n) (d : Nat) :=
  guardTerm (.binary Symbol.valid x w) (application w x (Pattern.width w d))
    (.numeral Base.Equations.literal)

def rootOk (w x : Term n) (d : Nat) :
    Proof Δ (expression (Pattern.width w d) (root w x d)) := by
  refine TreeScan.Orient.split (symbolOk w x) ?_ ?_
  · exact moveExpr (yes _ _ (.logical (.premise .zero))) (applyOk (.logical (.premise .zero)) d)
  · exact moveExpr (no _ _ (.logical (.premise .zero))) (literalOk _)

theorem widthEval (ρ : Fin n → Nat) (w : Term n) (d : Nat) :
    Pattern.eval ρ (Pattern.width w d) = Pattern.eval ρ w + d := by
  induction d with
  | zero => rfl
  | succ d ih => exact congrArg Nat.succ ih

theorem rootEval (ρ : Fin n → Nat) {q : Nat} (f : Program q) (d : Nat)
    (hw : Pattern.eval ρ w = q) (hp : Pattern.eval ρ x = program f) :
    Pattern.eval ρ (root w x d) = term (Pattern.up (.app f Term.var) d) := by
  have v : Pattern.eval ρ (.binary Symbol.valid x w) =
      Symbol.valid.eval (two (Pattern.eval ρ x) (Pattern.eval ρ w)) := rfl
  rw [hp,hw,(Symbol.validIff _ _).mpr ⟨f,rfl⟩] at v
  rw [root,guarded _ _ _ v]
  exact applicationEval ρ _ _ _ f d hw hp ((widthEval _ _ _).trans (congrArg (· + d) hw))

end TimeTravelZF.Arithmetic.Certificate.RootCode