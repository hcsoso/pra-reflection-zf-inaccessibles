import TimeTravelZF.BoundarySource
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n : Nat} {Δ : List (Formula n)}
variable {N h s i p t a b : Term n}

variable (seed : Program 1) (op : Program 3)

def blockStep : Program 3 := op.apply₃ (.proj 0) (.proj 1) (leftCode.apply₁ (.proj 2))
def block (N s b : Term n) :=
  Term.binary (Lists.fold rightCode (blockStep op)) b (.binary .pairCode N s)

def nilBlock (N s : Term n) : Proof Δ (.eq (block op N s .zero) s) :=
  (foldNil _ _ _).eqTrans (pairFields.right N s)

def consBlock (N s x b : Term n) :
    Proof Δ (.eq (block op N s (.binary .nodeCode x b)) (.ternary op x (block op N s b) N)) := by
  let pair := Term.binary .pairCode N s
  let xs : Fin 3 → Term n := Fin.cases x (Fin.cases (block op N s b) (Fin.cases pair Fin.elim0))
  exact (foldCons rightCode (blockStep op) x b pair).eqTrans
    (ternaryComp op (.proj 0) (.proj 1) _ xs (.equation (.proj 0 xs)) (.equation (.proj 1 xs))
      ((unaryComp .leftCode (.proj 2) xs (.equation (.proj 2 xs))).eqTrans (pairFields.left N s)))

def glues (N t b : Term n) :=
  Formula.eq (state seed op N (.binary Batch.extend t b)) (block op N (state seed op N t) b)

def glueEq {u v : Term n} (N t : Term n) (e : Proof Δ (.eq u v)) (h : Proof Δ (glues seed op N t u)) :
    Proof Δ (glues seed op N t v) :=
  (mapTwo (Machine.replay seed op) (mapTwo Batch.extend (.refl t) e.symmEq) (.refl N)).eqTrans
    (h.eqTrans (mapTwo (Lists.fold rightCode (blockStep op)) e (.refl _)))

def glueBase (N t : Term n) : Proof Δ (glues seed op N t .zero) :=
  (mapTwo (Machine.replay seed op) (extendNil t) (.refl N)).eqTrans (nilBlock op N _).symmEq

def glueStep (N t x b : Term n) (h : Proof Δ (glues seed op N t b)) :
    Proof Δ (glues seed op N t (.binary .nodeCode x b)) :=
  (mapTwo (Machine.replay seed op) (extendCons t x b) (.refl N)).eqTrans
    ((push seed op N x _).eqTrans ((mapThree op (.refl x) h (.refl N)).eqTrans
      (consBlock op _ _ _ _).symmEq))

def glueRebuilt (N t b i : Term n) : Proof Δ (glues seed op N t (.binary rebuild i b)) := by
  let A := glues seed op (rise N) (rise t) (.binary rebuild (.var 0) (rise b))
  have all : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,glues,state,block,Formula.instantiate,Formula.subst,Term.subst_binary,
        dropRise,Term.subst,Fin.cases_zero]
      exact glueEq seed op _ _ (rebuildZero _).symmEq (glueBase seed op _ _)
    · simp only [A,glues,state,block,atSuccessor,Formula.subst,Term.subst_binary,
        stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (glueEq seed op _ _ (rebuildNext _ _).symmEq
        (glueStep seed op _ _ _ _ assumeEq))
  simpa only [A,glues,state,block,Formula.instantiate,Formula.subst,Term.subst_binary,
    dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i all

def glueBlock (N t : Term n) (ok : Proof Δ (good b)) : Proof Δ (glues seed op N t b) :=
  glueEq seed op N t ok (glueRebuilt seed op N t b _)

end TimeTravelZF.Inaccessible.Deduction
