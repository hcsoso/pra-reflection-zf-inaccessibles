import TimeTravelZF.BoundaryLaunchSchedule
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c : Term n}

variable {N p u v s t r m : Term n}
open Target (packed savedPage runBatch)
open Source (cell)

namespace Merge
variable {z w q : Term n}

open Sequence.Journey (addr)
variable {l o f h : Term n}

namespace Reserve
variable {A B C D E F L H J : Term n}

namespace History
variable {R S : Term n}

namespace Generate
variable {policy : Program 3}

namespace Command
variable {cfg : Header n} {src : Row n} {e : Term n}

namespace Launch
variable {driver : Program 3}


def aligns (k : Nat) (policy : Program 3) (N g i : Term n) :=
  Formula.eq (trace k policy N g (amount i)) (Generate.tape k policy g i)

def law (k : Nat) (policy : Program 3) (N g i : Term n) :=
  Formula.imp (aligns k policy N g .zero)
    (.imp (Inputs.passes (checkCode k policy) i g) (aligns k policy N g i))

theorem substLaw {m : Nat} (σ : Fin n → Term m) (k : Nat) (policy : Program 3) (N g i : Term n) :
    (law k policy N g i).subst σ = law k policy (N.subst σ) (g.subst σ) (i.subst σ) := by
  simp only [law,aligns,trace,historyTerm,amount,Generate.tape,Inputs.passes,Inputs.bad,
    Formula.subst,Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_zero]

def advance (ih : Proof Δ (law k policy N g i)) :
    Proof Δ (law k policy N g (.unary .succ i)) := by
  let A := aligns k policy N g .zero
  let P := Inputs.passes (checkCode k policy) (.unary .succ i) g
  have steps : Proof (P :: A :: Δ) P := assumeEq
  have eq := Proof.impElim (.impElim (PRA.under P (PRA.under A ih))
    (.logical (.premise (.succ .zero)))) (Inputs.previous steps)
  have move := atNext (readGuard (Inputs.lastTest steps))
  exact .impIntro (.impIntro ((further k policy N g (.unary .succ i)).eqTrans
    ((mapTwo (game k).snoc eq (.refl _)).eqTrans move)))

def inductionLaw (k : Nat) (policy : Program 3) (N g i : Term n) :
    Proof Δ (law k policy N g i) := by
  let A := law k policy (rise N) (rise g) (.var 0)
  have all : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.imp (.eq _ _) (.eq _ _))) ?_ ?_
    · simp only [A,Formula.instantiate,substLaw,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (.impIntro (.logical (.premise (.succ .zero))))
    · simp only [A,atSuccessor,substLaw,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (Launch.advance (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,substLaw,dropRise,Term.subst,Fin.cases_zero] using
    Proof.allElim i all

def atRoot (steps : Proof Δ (Inputs.passes (checkCode k policy) i (root k c a))) :
    Proof Δ ((game k).accepts (schedule k policy) (amount c) (root k c a) (amount i)) := by
  let v := root k c a
  have F := readRoot (Δ := Δ) k c a
  have eq := Proof.impElim (.impElim (inductionLaw k policy (limit c) v i)
    (setup policy (limit c) F.tape)) steps
  have ok := legalAt (incomingRoot k c a) steps (withinSelf i)
  exact (mapTwo (game k).legal F.budget.symmEq eq).eqTrans ok

def atZero (k : Nat) (policy : Program 3) (c a : Term n) :
    Proof Δ ((game k).accepts (schedule k policy) (amount c) (root k c a) .zero) :=
  (mapTwo (game k).legal (.refl _) (historyBase _ _ _ _)).eqTrans
    (Permanent.legal (Deduction.empty (Machine.init k) (moves k) (amount c)))

def atOne (k : Nat) (policy : Program 3) (c a : Term n) :
    Proof Δ ((game k).accepts (schedule k policy) (amount c) (root k c a) (.unary .succ .zero)) :=
  (mapTwo (game k).legal (.refl _) (firstEq _ _ _ _)).eqTrans
    (Permanent.legal (openingResult (amount c) (withinSelf (.numeral k))))

def castTime (e : Proof Δ (.eq j i))
    (h : Proof Δ ((game k).accepts (schedule k policy) (amount c) (root k c a) i)) :
    Proof Δ ((game k).accepts (schedule k policy) (amount c) (root k c a) j) :=
  (mapTwo (game k).legal (.refl _) (mapThree (Stopping.history (game k).snoc (schedule k policy))
    e (.refl _) (.refl _))).eqTrans h

def reduceSteps (e : Proof Δ (.eq i (.unary .succ j)))
    (h : Proof Δ (Inputs.passes (checkCode k policy) i g)) :
    Proof Δ (Inputs.passes (checkCode k policy) j g) :=
  Inputs.previous ((mapTwo (Inputs.check (checkCode k policy)) e.symmEq (.refl _)).eqTrans h)

def atSucc (steps : Proof Δ (Inputs.passes (checkCode k policy) i (root k c a))) :
    Proof Δ ((game k).accepts (schedule k policy) (amount c) (root k c a) (.unary .succ i)) := by
  let Q := Formula.eq i (.unary .succ (.unary .pred i))
  refine casesOf (P := .eq i .zero) (Q := Q) (zeroCases i)
    (castTime (mapOne .succ assumeEq) (atOne _ _ _ _)) ?_
  have e : Proof (Q :: Δ) Q := assumeEq
  exact castTime (mapOne .succ e) (atRoot (reduceSteps e (PRA.under Q steps)))

def accepted (steps : Proof Δ (Inputs.passes (checkCode k policy) i (root k c a))) :
    Proof Δ ((game k).accepts (schedule k policy) (amount c) (root k c a) i) := by
  let Q := Formula.eq i (.unary .succ (.unary .pred i))
  refine casesOf (P := .eq i .zero) (Q := Q) (zeroCases i)
    (castTime assumeEq (atZero _ _ _ _)) ?_
  have e : Proof (Q :: Δ) Q := assumeEq
  exact castTime e (atSucc (reduceSteps e (PRA.under Q steps)))

def acceptedInPRA (k : Nat) (policy : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.imp (Inputs.passes (checkCode k policy) (.var 0)
      (root k (.var 2) (.var 1))) ((game k).accepts (schedule k policy)
        (amount (.var 2)) (root k (.var 2) (.var 1)) (.var 0)))))) :=
  .allIntro (.allIntro (.allIntro (.impIntro (accepted assumeEq))))

end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
