import TimeTravelZF.BoundaryTIReaderProgram
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer.Reader
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Library TreeScan.Library.Partial
variable {n : Nat} {Δ : List (Formula n)}
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs
open Source.Quote (form)
open Library.Encode (val)
open TreeScan.Travel.Agreement
open Literal (rep stepPair successorBody)
open Aux.Rows (vacant represents)
variable {q : Program 3} {i d g r : Term n}

open Script.Counter.Evaluation.Conflict (recursor)
variable {p : Term n}

def room (p d i : Term n) := Term.binary .add d (.binary .sub p i)
def claim (q : Program 3) (p d i : Term n) :=
  Formula.imp (Internal.lower p i) (.imp (Internal.lower d .one)
    (Transfer.checked (scanner q) (room p d i) (script i) (frame i)))

theorem plain (q : Program 3) (p d i : Term n) : QuantifierFree (claim q p d i) :=
  .imp (.eq _ _) (.imp (.eq _ _) (.conj (.eq _ _) (.eq _ _)))

def enough (p i : Term n) (h : Proof Δ (Internal.lower d .one)) :
    Proof Δ (Internal.lower (room p d i) .one) :=
  extendBound (fitOfGap (Proof.refl (.binary .add d (.binary .sub p i)))) h

def change {a b j : Term n} (e : Proof Δ (.eq a b)) (k : Proof Δ (.eq d j))
    (ok : Proof Δ (Transfer.checked q d a g)) : Proof Δ (Transfer.checked q j b g) :=
  .conjIntro (TreeScan.transport e.symmEq (.refl _) (.conjLeft ok))
    (WidthScan.change e k (.conjRight ok))

def base (q : Program 3) (p d : Term n) : Proof Δ (claim q p d .zero) :=
  .impIntro (.impIntro (change scriptZero.symmEq (.refl _)
    (zeroCheck q (enough p .zero (.logical (.premise .zero))))))

def next (ih : Proof Δ (claim q p d i)) : Proof Δ (claim q p d (.unary .succ i)) := by
  let A := Internal.lower p (.unary .succ i)
  let B := Internal.lower d .one
  have h : Proof (B :: A :: Δ) A := .logical (.premise (.succ .zero))
  have k : Proof (B :: A :: Δ) B := .logical (.premise .zero)
  have e := (mapTwo .add (Proof.refl d) (Script.gapNext h)).eqTrans (addSucc _ _)
  have prev := Proof.impElim (Proof.impElim (PRA.under B (PRA.under A ih)) (withinPrev h)) k
  have down := change (.refl _) e prev
  have done := step q (enough p (.unary .succ i) k) down
  exact .impIntro (.impIntro (change (scriptSucc i).symmEq (.refl _) done))

theorem claimSubst {m : Nat} (σ : Fin n → Term m) (q : Program 3) (p d i : Term n) :
    (claim q p d i).subst σ = claim q (p.subst σ) (d.subst σ) (i.subst σ) := by
  simp only [claim,room,Transfer.checked,TreeScan.provesAt,WidthScan.valid,WidthScan.run,
    WidthScan.key,WidthScan.reserve,Travel.plus,Travel.pair,subFrame,script,recursor,Internal.lower,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one]

def build (q : Program 3) (p : Term n) (h : Proof Δ (Internal.lower d .one)) :
    Proof Δ (Transfer.checked (scanner q) d (script p) (frame p)) := by
  let A := claim q (rise p) (rise d) (.var 0)
  have all : Proof Δ (.all A) := by
    refine .induction A (plain _ _ _ _) ?_ ?_
    · simp only [A,Formula.instantiate,claimSubst,dropRise,Term.subst,Fin.cases_zero]
      exact base q p d
    · simp only [A,atSuccessor,claimSubst,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (next (.logical (.premise .zero)))
  have result := Proof.allElim p all
  simp only [A,Formula.instantiate,claimSubst,dropRise,Term.subst,Fin.cases_zero] at result
  have e := (mapTwo .add (Proof.refl (Δ := Δ) d) (diffSelf p)).eqTrans (addZero d)
  exact change (.refl _) e (.impElim (.impElim result (withinSelf _)) h)

def readInPRA (q : Program 3) :
    Proof (n := 0) [] (.all (.all (.imp (Internal.lower (.var 0) .one)
      (Transfer.checked (scanner q) (.var 0) (script (.var 1)) (frame (.var 1)))))) :=
  .allIntro (.allIntro (.impIntro (build q _ (.logical (.premise .zero)))))

end TimeTravelZF.Inaccessible.Induction.Transfer.Reader
