import TimeTravelZF.CounterPrograms
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

namespace Script.Counter
open Script.Scan TreeScan
variable {n : Nat} {Δ : List (Formula n)} {p a l t x y s d : Term n}

namespace Numerals
open Rename
variable {r k i j u v : Term n} {f : Program 2}

open TreeScan.Travel.Inputs (Test.term Test.termEq)
variable {g b w q h : Term n}

def addNo (i w g : Term n) := TreeScan.push (negCode (existsNum i w)) g
def bundle (p w g : Term n) := Term.binary .pairCode p (.binary .pairCode w g)
def backStep (j g z : Term n) :=
  addNo (.binary .sub (.unary .leftCode z) (.unary .succ j))
    (.unary .leftCode (.unary .rightCode z)) g

def baseP := rightCode.apply₁ rightCode
def stepP := Test.term (backStep (.var 0 : Term 3) (.var 1) (.var 2))
def path (j p w g : Term n) :=
  Term.binary (.recNat baseP stepP) j (bundle p w g)
def atLevel (p w g i : Term n) := path (.binary .sub p i) p w g

def root (p w g : Term n) : Proof Δ (.eq (atLevel p w g p) g) := by
  let z := bundle p w g
  let xs : Fin 1 → Term n := Fin.cases z Fin.elim0
  have e := (unaryComp .rightCode .rightCode xs (pairFields.right (Γ := Δ) p (.binary .pairCode w g))).eqTrans
    (pairFields.right _ _)
  exact (mapTwo (.recNat baseP stepP) (diffSelf _) (.refl z)).eqTrans
    ((recBase z baseP stepP).eqTrans e)

def noEq (e : Proof Δ (.eq i j)) (h : Proof Δ (.eq w x)) (g : Term n) :
    Proof Δ (.eq (addNo i w g) (addNo j x g)) :=
  mapTwo .nodeCode (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
    (joinEq (mapTwo .nodeCode (.refl _) (mapTwo .pairCode (.refl .zero) (mapOne .succ h)))
      (mapOne numeralZF e)))) (.refl _)

def pathNext (j p w g : Term n) :
    Proof Δ (.eq (path (.unary .succ j) p w g)
      (addNo (.binary .sub p (.unary .succ j)) w (path j p w g))) := by
  let z := bundle p w g
  let xs : Fin 3 → Term n := Fin.cases j (Fin.cases (path j p w g) (Fin.cases z Fin.elim0))
  have e := Test.termEq (Δ := Δ) xs (backStep (.var 0) (.var 1) (.var 2))
  simp only [backStep,addNo,negCode,existsNum,body,num,memAt,existsCode,sourceJoin,joinCode,
    tagTerm,TreeScan.push,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one,
    substLit,Term.subst] at e
  have pair := pairFields.right (Γ := Δ) p (.binary .pairCode w g)
  have left := pairFields.left (Γ := Δ) p (.binary .pairCode w g)
  have second := (mapOne .leftCode pair).eqTrans (pairFields.left _ _)
  exact (recStep j z baseP stepP).eqTrans (e.eqTrans
    (noEq (mapTwo .sub left (.refl _)) second _))

/-- Reversing the index makes the context in the recursive right
branch exactly the context in the induction hypothesis. -/
def levelEq (w g : Term n) (fit : Proof Δ (Internal.lower p (.unary .succ i))) :
    Proof Δ (.eq (atLevel p w g i) (addNo i w (atLevel p w g (.unary .succ i)))) := by
  have gap := gapNext fit
  have e := (mapTwo .sub (.refl p) gap.symmEq).eqTrans (gapTwice (withinPrev fit))
  exact (mapTwo (.recNat baseP stepP) gap (.refl (bundle p w g))).eqTrans
    ((pathNext _ _ _ _).eqTrans (noEq e (.refl w) _))

def moveContext (e : Proof Δ (.eq g h)) (sub : Proof Δ (segment q d g b t)) :
    Proof Δ (segment q d h b t) := by
  have fr := mapTwo .pairCode (.refl q) (mapTwo .pairCode (.refl d) e.symmEq)
  have st := mapOne .succ (mapTwo .nodeCode fr (.refl b))
  exact .conjIntro (.conjLeft sub)
    ((mapTwo (scriptRun rules) (.refl t) st).eqTrans (.conjRight sub))

def moveScript (e : Proof Δ (.eq q x)) (sub : Proof Δ (segment q d g b t)) :
    Proof Δ (segment x d g b t) := by
  have fr := mapTwo .pairCode e.symmEq (.refl (.binary .pairCode d g))
  have st := mapOne .succ (mapTwo .nodeCode fr (.refl b))
  exact .conjIntro (replaceBound e (.refl _) (.conjLeft sub))
    ((mapTwo (scriptRun rules) (.refl t) st).eqTrans (.conjRight sub))

end Numerals

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
