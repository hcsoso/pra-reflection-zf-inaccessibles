import TimeTravelZF.CounterNaturality

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

namespace Script.Counter
open Script.Scan TreeScan
variable {n : Nat} {Δ : List (Formula n)} {p a l t x y s d : Term n}

namespace Evaluation
open TreeScan.Travel.Inputs
open TreeScan.Travel.Agreement.ProofTree.Depth.Ledger.Seal.Back.Uniform
variable {g b q w : Term n} {xs : List (Term n)} {P Q : Formula n}

namespace Conflict
open Template
open Numerals (moveContext moveScript)
variable {m : Nat} {i j h : Term n}

theorem subGrow (σ : Fin m → Term n) (i q : Term m) :
    (grow i q).subst σ = grow (i.subst σ) (q.subst σ) := by
  simp only [grow,Counter.join,Counter.args,forceCode,TreeScan.push,negCode,
    Term.subst_binary,Term.subst_unary,Term.subst_one,Numerals.substLit,subCounter,nextScript,subScript]
  rw [litSlots σ]
  rfl

theorem subLonger (σ : Fin m → Term n) (i t : Term m) :
    (longer i t).subst σ = longer (i.subst σ) (t.subst σ) := by
  simp only [longer,Term.subst_binary,Term.subst_unary,nextScript,subCost]
  rw [litSlots σ]
  rfl

def recursor (z : Term 1) (s : Term 3) (i : Term n) :=
  Term.binary (.recNat (Test.term z) (Test.term s)) i .zero

def baseEq (z : Term 1) (s : Term 3) :
    Proof Δ (.eq (recursor z s .zero) (z.subst (Fin.cases .zero Fin.elim0))) :=
  (recBase .zero _ _).eqTrans (Test.termEq _ _)

def stepEq (z : Term 1) (s : Term 3) (i : Term n) :
    Proof Δ (.eq (recursor z s (.unary .succ i))
      (s.subst (Fin.cases i (Fin.cases (recursor z s i) (Fin.cases .zero Fin.elim0))))) :=
  (recStep i .zero _ _).eqTrans (Test.termEq _ _)

def script (i : Term n) := recursor (initialScript 1).program (grow (.var 0) (.var 1)) i
def total (i : Term n) := recursor (initialScript 1).cost (longer (.var 0) (.var 1)) i

def firstScript : Proof Δ (.eq (script .zero) (initialScript n).program) := by
  have h := baseEq (Δ := Δ) (initialScript 1).program (grow (.var 0) (.var 1))
  simp only [initialScript,subScript] at h
  rw [litSlots (Fin.cases (.zero : Term n) Fin.elim0)] at h
  exact h

def firstTotal : Proof Δ (.eq (total .zero) (initialScript n).cost) := by
  have h := baseEq (Δ := Δ) (initialScript 1).cost (longer (.var 0) (.var 1))
  simp only [initialScript,subCost] at h
  rw [litSlots (Fin.cases (.zero : Term n) Fin.elim0)] at h
  exact h

def nextProgram (i : Term n) : Proof Δ (.eq (script (.unary .succ i)) (grow i (script i))) := by
  have h := stepEq (Δ := Δ) (initialScript 1).program (grow (.var 0) (.var 1)) i
  rw [subGrow] at h
  exact h

def nextTotal (i : Term n) : Proof Δ (.eq (total (.unary .succ i)) (longer i (total i))) := by
  have h := stepEq (Δ := Δ) (initialScript 1).cost (longer (.var 0) (.var 1)) i
  rw [subLonger] at h
  exact h

def counterEq (e : Proof Δ (.eq i j)) : Proof Δ (.eq (counter i) (counter j)) := by
  let a := counter (.var 0 : Term (n+1))
  have inst (t : Term n) :
      (Formula.eq (rise (counter i)) a).instantiate t = Formula.eq (counter i) (counter t) := by
    simp only [a,Formula.instantiate,Formula.subst,dropRise,subCounter,Term.subst,Fin.cases_zero]
  rw [← inst j]
  refine Proof.replace _ e ?_
  rw [inst]
  exact .refl _

def down (j g z : Term n) := deeper (.binary .sub (.unary .leftCode z) (.unary .succ j)) g
def downP := Test.term (down (.var 0 : Term 3) (.var 1) (.var 2))
def path (j p g : Term n) :=
  Term.binary (.recNat Numerals.baseP downP) j (Numerals.bundle p .zero g)
def here (p g i : Term n) := path (.binary .sub p i) p g

def root (p g : Term n) : Proof Δ (.eq (here p g p) g) := by
  let z := Numerals.bundle p .zero g
  let xs : Fin 1 → Term n := Fin.cases z Fin.elim0
  have e := (unaryComp .rightCode .rightCode xs (pairFields.right (Γ := Δ) p (.binary .pairCode .zero g))).eqTrans
    (pairFields.right _ _)
  exact (mapTwo (.recNat Numerals.baseP downP) (diffSelf _) (.refl z)).eqTrans
    ((recBase z Numerals.baseP downP).eqTrans e)

def deeperEq (e : Proof Δ (.eq i j)) (g : Term n) :
    Proof Δ (.eq (deeper i g) (deeper j g)) :=
  mapTwo .nodeCode (counterEq e) (mapTwo .nodeCode
    (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (counterEq e))) (.refl _))

def pathNext (j p g : Term n) :
    Proof Δ (.eq (path (.unary .succ j) p g)
      (deeper (.binary .sub p (.unary .succ j)) (path j p g))) := by
  let z := Numerals.bundle p .zero g
  let xs : Fin 3 → Term n := Fin.cases j (Fin.cases (path j p g) (Fin.cases z Fin.elim0))
  have e := Test.termEq (Δ := Δ) xs (down (.var 0) (.var 1) (.var 2))
  simp only [down,deeper,negCode,TreeScan.push,Term.subst_binary,subCounter,Term.subst_unary,
    Term.subst_one,Term.subst] at e
  have left := pairFields.left (Γ := Δ) p (.binary .pairCode .zero g)
  exact (recStep j z Numerals.baseP downP).eqTrans (e.eqTrans
    (deeperEq (mapTwo .sub left (.refl _)) _))

def levelEq (g : Term n) (fit : Proof Δ (Internal.lower p (.unary .succ i))) :
    Proof Δ (.eq (here p g i) (deeper i (here p g (.unary .succ i)))) := by
  have gap := gapNext fit
  have e := (mapTwo .sub (.refl p) gap.symmEq).eqTrans (gapTwice (withinPrev fit))
  exact (mapTwo (.recNat Numerals.baseP downP) gap (.refl (Numerals.bundle p .zero g))).eqTrans
    ((pathNext _ _ _).eqTrans (deeperEq e _))

end Conflict

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
