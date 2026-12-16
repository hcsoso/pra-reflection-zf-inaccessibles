import TimeTravelZF.GraphMembership

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Grid
open Script.Scan
variable {x y i j k g h a b c d t u v : Term n}

def rowsStep : Program 3 :=
  Lists.append.apply₂ ((Lists.transform rowOp).apply₂ (.proj 2) (.proj 0)) (.proj 1)
def rows (g h : Term n) := Term.binary (Lists.fold (.zero 1) rowsStep) g h

def rowsCons (x g h : Term n) :
    Proof Δ (.eq (rows (push x g) h) (cat (row h x) (rows g h))) := by
  let ys := input x (rows g h) h
  exact (foldCons (.zero 1) rowsStep x g h).eqTrans
    (binaryComp Lists.append _ (.proj 1) ys
      (binaryComp (Lists.transform rowOp) (.proj 2) (.proj 0) ys
        (.equation (.proj 2 ys)) (.equation (.proj 0 ys))) (.equation (.proj 1 ys)))

def rowsLaw : Law where
  claim g h p := .imp (mem g (fst p)) (.imp (mem h (snd p))
    (mem (rows g h) (pair (fst p) (snd p))))
  free _ _ _ := .imp (.eq _ _) (.imp (.eq _ _) (.eq _ _))
  subst := by
    intros
    simp only [mem,rows,fst,snd,pair,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one]

def rowsRules : rowsLaw.Rules where
  nil _ p := .impIntro (.absurd (.impElim (nilFalse (fst p)) assumeEq))
  cons := by
    intro m Γ x g h p ih
    let D := mem h (snd p) :: mem (push x g) (fst p) :: Γ
    have first : Proof D (mem (push x g) (fst p)) := .logical (.premise (.succ .zero))
    have last : Proof D (mem h (snd p)) := assumeEq
    refine .impIntro (.impIntro (changeMem (rowsCons x g h) ?_))
    refine splitMem first (.impIntro (catLeft _ ?_)) (.impIntro (catRight _ ?_))
    · exact changeMem (mapTwo (Lists.transform rowOp) (.refl h) assumeEq)
        (rowMem _ (PRA.under _ last))
    · exact .impElim (.impElim (PRA.under _ (PRA.under _ (PRA.under _ ih))) assumeEq)
        (PRA.under _ last)

def gridMem (l : Proof Δ (mem g i)) (r : Proof Δ (mem h j)) :
    Proof Δ (mem (rows g h) (pair i j)) := by
  have a : Proof Δ (.eq (fst (pair i j)) i) := pairFields.left _ _
  have b : Proof Δ (.eq (snd (pair i j)) j) := pairFields.right _ _
  have ok := Proof.impElim (Proof.impElim (rowsLaw.prove rowsRules g h (pair i j))
    ((mapTwo Lists.member (.refl _) a).eqTrans l)) ((mapTwo Lists.member (.refl _) b).eqTrans r)
  exact (mapTwo Lists.member (.refl _) (mapTwo .pairCode a b).symmEq).eqTrans ok

end TreeScan.Travel.Grid

end TimeTravelZF.Aux.Replay.Numeric.Internal
