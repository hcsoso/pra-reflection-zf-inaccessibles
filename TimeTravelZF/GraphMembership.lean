import TimeTravelZF.TripReserve

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Grid
open Script.Scan
variable {x y i j k g h a b c d t u v : Term n}

def nilFalse (x : Term n) : Proof Δ (mem .zero x).neg := by
  have e := (foldNil (Δ := Δ) (.zero 1) hit x).eqTrans (.equation (.zero _))
  exact .impIntro (.impElim (.succNotZero .zero)
    ((assumeEq : Proof (mem .zero x :: Δ) (mem .zero x)).symmEq.eqTrans (PRA.under _ e)))

def splitMem {R : Formula n} (ok : Proof Δ (mem (push x g) a))
    (eq : Proof Δ (.imp (.eq x a) R)) (later : Proof Δ (.imp (mem g a) R)) : Proof Δ R :=
  headOrTail ((memCons x g a).symmEq.eqTrans ok) eq later

def changeMem (e : Proof Δ (.eq g h)) (p : Proof Δ (mem h a)) : Proof Δ (mem g a) :=
  (mapTwo Lists.member e (.refl _)).eqTrans p

def catLaw : Law where
  claim g h x := .conj (.imp (mem g x) (mem (cat g h) x)) (.imp (mem h x) (mem (cat g h) x))
  free _ _ _ := .conj (.imp (.eq _ _) (.eq _ _)) (.imp (.eq _ _) (.eq _ _))
  subst := by intros; simp only [mem,cat,Formula.subst,Term.subst_binary,Term.subst_one]

def catRules : catLaw.Rules where
  nil h x := .conjIntro (.impIntro (.absurd (.impElim (nilFalse x) assumeEq)))
    (.impIntro (changeMem (catNil h) assumeEq))
  cons := by
    intro m Γ y g h x ih
    have left : Proof Γ (.imp (mem g x) (mem (cat g h) x)) := .conjLeft ih
    have right : Proof Γ (.imp (mem h x) (mem (cat g h) x)) := .conjRight ih
    refine .conjIntro (.impIntro (changeMem (catCons y g h) ?_))
      (.impIntro (changeMem (catCons y g h) (memTail y (.impElim (PRA.under _ right) assumeEq))))
    refine splitMem (x := y) (g := g) (a := x) assumeEq (.impIntro ?_) (.impIntro ?_)
    · exact (mapTwo Lists.member (.refl _) (Proof.symmEq assumeEq)).eqTrans (memHead y _)
    · exact memTail y (.impElim (PRA.under _ (PRA.under _ left)) assumeEq)

def catLeft (h : Term n) (ok : Proof Δ (mem g x)) : Proof Δ (mem (cat g h) x) :=
  .impElim (.conjLeft (catLaw.prove catRules g h x)) ok

def catRight (g : Term n) (ok : Proof Δ (mem h x)) : Proof Δ (mem (cat g h) x) :=
  .impElim (.conjRight (catLaw.prove catRules g h x)) ok

def rowOp : Program 2 := pairCode.apply₂ (.proj 1) (.proj 0)
def row (g i : Term n) := mapped rowOp g i

def rowCons (x g i : Term n) :
    Proof Δ (.eq (row (push x g) i) (push (pair i x) (row g i))) := by
  let ys : Fin 2 → Term n := Fin.cases x (Fin.cases i Fin.elim0)
  exact (mappedCons rowOp x g i).eqTrans (mapTwo .nodeCode
    (binaryComp .pairCode (.proj 1) (.proj 0) ys (.equation (.proj 1 ys))
      (.equation (.proj 0 ys))) (.refl _))

def rowLaw : Law where
  claim g i j := .imp (mem g j) (mem (row g i) (pair i j))
  free _ _ _ := .imp (.eq _ _) (.eq _ _)
  subst := by intros; simp only [mem,row,mapped,pair,Formula.subst,Term.subst_binary,Term.subst_one]

def rowRules : rowLaw.Rules where
  nil _ j := .impIntro (.absurd (.impElim (nilFalse j) assumeEq))
  cons := by
    intro m Γ x g i j ih
    refine .impIntro (changeMem (rowCons x g i) ?_)
    refine splitMem (x := x) (g := g) (a := j) assumeEq (.impIntro ?_) (.impIntro ?_)
    · exact (mapTwo Lists.member (.refl _) (mapTwo .pairCode (.refl i)
        (Proof.symmEq assumeEq))).eqTrans (memHead _ _)
    · exact memTail _ (.impElim (PRA.under _ (PRA.under _ ih)) assumeEq)

def rowMem (i : Term n) (ok : Proof Δ (mem g j)) : Proof Δ (mem (row g i) (pair i j)) :=
  .impElim (rowLaw.prove rowRules g i j) ok

end TreeScan.Travel.Grid

end TimeTravelZF.Aux.Replay.Numeric.Internal
