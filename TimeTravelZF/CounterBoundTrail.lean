import TimeTravelZF.CounterBoundRun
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

open Template
variable {ρ : Rename.Slots n} {Γ Ω : List Pattern} {A : Pattern}

namespace Graph
open Extension
namespace Bounded
open Graph.Trace
variable {m : Nat} {i j : Term n}

open Conflict (subPattern subScript subCost litSlots)

theorem subBelow (σ : Fin m → Term n) (i : Term m) :
    (below i).subst σ = below (i.subst σ) := by
  unfold below
  rw [subPattern,litSlots]
  rfl

theorem subTest (σ : Fin m → Term n) (i : Term m) :
    (test i).subst σ = test (i.subst σ) := by
  unfold test
  rw [subPattern,litSlots]
  rfl

theorem subGrow (σ : Fin m → Term n) (i x q : Term m) :
    (grow i x q).subst σ = grow (i.subst σ) (x.subst σ) (q.subst σ) := by
  simp only [grow,tailCode,Counter.join,Counter.args,TreeScan.push,negCode,forceCode,
    Term.subst_binary,Term.subst_unary,Term.subst_one,Numerals.substLit,subBelow,subTest,
    splitScript,subScript]
  rw [litSlots σ]
  rfl

theorem subLonger (σ : Fin m → Term n) (i y t : Term m) :
    (longer i y t).subst σ = longer (i.subst σ) (y.subst σ) (t.subst σ) := by
  simp only [longer,tailCost,Term.subst_binary,Term.subst_unary,splitScript,subCost]
  rw [litSlots σ]
  rfl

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
  mapTwo .nodeCode (belowEq e) (mapTwo .nodeCode
    (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (belowEq e)))
    (mapTwo .nodeCode (mapTwo .nodeCode (.refl _) (Conflict.byValue .zero e)) (.refl _)))

def pathNext (j p g : Term n) :
    Proof Δ (.eq (path (.unary .succ j) p g)
      (deeper (.binary .sub p (.unary .succ j)) (path j p g))) := by
  let z := Numerals.bundle p .zero g
  let xs : Fin 3 → Term n := Fin.cases j (Fin.cases (path j p g) (Fin.cases z Fin.elim0))
  have e := Test.termEq (Δ := Δ) xs (down (.var 0) (.var 1) (.var 2))
  simp only [down,deeper,negCode,TreeScan.push,Term.subst_binary,subBelow,subTest,Term.subst_unary,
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


end Bounded
end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
