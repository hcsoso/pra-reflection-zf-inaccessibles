import TimeTravelZF.CertificateSessionSeedSymbols

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.SeedSymbols
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open PathCode
open TreeScan.Travel.Agreement hiding project
open TreeScan.Travel.Inputs.Test (termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {n m : Nat} {Δ : List (Formula n)} {x y z f w e : Term n}
set_option maxHeartbeats 650000


open TreeScan.Travel.Inputs (Test.term)
open Inaccessible.Induction.Transfer (Book)
set_option maxRecDepth 12000

def keeps (f : Program 2) (x e : Term n) :=
  Formula.imp (symbolOk (.numeral 3) e) (symbolOk (.numeral 3) (.binary f x e))

theorem keepsSub (f : Program 2) (x e : Term n) :
    (keeps f (.var 0) (.var 1)).subst (slots x e) = keeps f x e := by
  simp only [keeps,symbolOk,Formula.subst,Term.subst_binary,Term.subst_one,numberSubst,Term.subst]
  rfl

def travel (x : Term n) (h : Proof Δ (symbolOk (.numeral 3) e)) :
    Proof Δ (symbolOk (.numeral 3) (.binary PathCode.travel x e)) := by
  refine .impElim (AnswerCode.Route.Plan.inductionOn (keeps PathCode.travel)
    (.imp (.eq _ _) (.eq _ _)) (keepsSub _) ?_ ?_ x e) h
  · intro j Γ a
    refine .impIntro (move ((foldNil (.proj 0) _ a).eqTrans (.equation (.proj 0 _)))
      (.logical (.premise .zero)))
  · intro j Γ a b g ih
    let V := symbolOk (.numeral 3) g
    let r := Term.binary PathCode.travel b g
    let σ : Fin 3 → Term j := Fin.cases a (Fin.cases r (Fin.cases g Fin.elim0))
    have step := termEq (Δ := V :: Γ) σ (PathCode.turn (.var 0) (.var 1))
    simp only [PathCode.turn,Traversal.choose,PathCode.unary,GateCode.app,cons,
      Term.subst_ternary,Term.subst_binary,numberSubst,Term.subst] at step
    have prev := (PRA.under V ih).impElim (.logical (.premise .zero))
    exact .impIntro (move ((foldCons (.proj 0) _ a b g).eqTrans step) (turn a prev))

def offer (x : Term n) (h : Proof Δ (symbolOk (.numeral 3) e)) :
    Proof Δ (symbolOk (.numeral 3)
      (PathCode.guard 3 (.numeral (program TreeScan.current)) (.binary PathCode.travel x e)
        (.numeral (program (constNat 3 1))))) :=
  guard (fixedSymbol _) (travel x h) (fixedSymbol _)

def index (x : Term n) (h : Proof Δ (symbolOk (.numeral 3) e)) :
    Proof Δ (symbolOk (.numeral 3) (.binary PathCode.index x e)) := by
  refine .impElim (AnswerCode.Route.Plan.inductionOn (keeps PathCode.index)
    (.imp (.eq _ _) (.eq _ _)) (keepsSub _) ?_ ?_ x e) h
  · intro j Γ a
    let σ : Fin 1 → Term j := Fin.cases a Fin.elim0
    have base := termEq (Δ := Γ) σ (.numeral (program (.zero 3)))
    rw [numberSubst] at base
    exact .impIntro (move (PRA.under _ ((foldNil _ _ a).eqTrans base)) (fixedSymbol (.zero 3)))
  · intro j Γ a b g ih
    let V := symbolOk (.numeral 3) g
    let r := Term.binary PathCode.index b g
    let σ : Fin 3 → Term j := Fin.cases a (Fin.cases r (Fin.cases g Fin.elim0))
    have step := termEq (Δ := V :: Γ) σ (PathCode.either 3 PathCode.offer (.var 1))
    simp only [PathCode.either,PathCode.guard,PathCode.offer,PathCode.branch,PathCode.binary,
      GateCode.threeArgs,GateCode.app,cons,Term.subst_binary,numberSubst,Term.subst] at step
    have first : Proof (V :: Γ) V := .logical (.premise .zero)
    have prev := (PRA.under V ih).impElim first
    exact .impIntro (move ((foldCons _ _ a b g).eqTrans step) (either (offer a first) prev))

def table (h : Proof Δ (symbolOk (.numeral 2) x)) :
    Proof Δ (symbolOk (.numeral 3) (PathCode.table x)) :=
  index _ (start h)

end TimeTravelZF.Arithmetic.Certificate.SeedSymbols
