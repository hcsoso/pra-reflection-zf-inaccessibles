import TimeTravelZF.NegationScope

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace Script.Scan

abbrev Branches := Nat → Program 2

def dispatch (f : Branches) : Nat → Program 2 → Program 2
  | 0, _ => .zero 2
  | k+1, q => ifZero.apply₃ q (f 0) (dispatch (fun j => f (j+1)) k (pred.apply₁ q))

def selected (k : Nat) (f : Branches) (q : Program 2) (xs : Fin 2 → Term n)
    {j : Nat} (lt : j < k) (e : Proof Δ (.eq (.app q xs) (.numeral j))) :
    Proof Δ (.eq (.app (dispatch f k q) xs) (.app (f j) xs)) := by
  induction k generalizing f q j with
  | zero => exact False.elim (Nat.not_lt_zero _ lt)
  | succ k ih =>
    cases j with
    | zero => exact takeZero _ _ _ xs e (.refl _)
    | succ j =>
      have d := (unaryComp .pred _ xs e).eqTrans (predSucc (.numeral j))
      exact takeSucc _ _ _ xs (i := .numeral j) e
        (ih (fun a => f (a+1)) _ (Nat.lt_of_succ_lt_succ lt) d)

/-- A positive result forces a branch in the finite list, including
when the tag is an open term. The default case is zero. -/
def byTag {R : Formula n} (k : Nat) (f : Branches) (q : Program 2)
    (xs : Fin 2 → Term n) (h : Proof Δ (nonzeroTerm (.app (dispatch f k q) xs)))
    (cases : ∀ j, j < k → Proof Δ (.imp (.eq (.app q xs) (.numeral j)) R)) :
    Proof Δ R := by
  induction k generalizing f q Δ with
  | zero => exact .absurd (.impElim h (.equation (.zero xs)))
  | succ k ih =>
    let P := Formula.eq (.app q xs) .zero
    have split : Proof Δ (.imp P.neg P.neg) := .impIntro (.logical (.premise .zero))
    refine casesOf (P := P) (Q := P.neg) split ?_ ?_
    · exact .impElim (PRA.under _ (cases 0 (Nat.zero_lt_succ _))) assumeEq
    · have pos : Proof (P.neg :: Δ) (.eq (.app q xs) (.unary .succ (.unary .pred (.app q xs)))) :=
        .impElim (zeroCases _) (.logical (.premise .zero))
      let tail := dispatch (fun j => f (j+1)) k (pred.apply₁ q)
      have e := takeSucc q (f 0) tail xs pos (.refl _)
      refine ih (fun j => f (j+1)) (pred.apply₁ q) (liveEq e (PRA.under _ h)) ?_
      intro j lt
      have d := unaryComp .pred q xs (Δ := P.neg :: Δ) (.refl _)
      refine .impIntro (.impElim (PRA.under _ (PRA.under _ (cases (j+1) (Nat.succ_lt_succ lt)))) ?_)
      exact (PRA.under _ pos).eqTrans (mapOne .succ
        ((PRA.under _ d.symmEq).eqTrans assumeEq))

def tagProgram := Lowering.tagP Source.codeP
def checkerBranches := Rule.branch axiomCode
def chooseRule := dispatch checkerBranches 11 tagProgram

theorem ruleCode : rules = ifZero.apply₃ Source.codeP (.zero 2) chooseRule := rfl

def checkerOpen (f t : Term n) : Proof Δ (.eq (.binary rules f t)
    (.ternary .ifZero (.unary .leftCode f) .zero (.binary chooseRule f t))) := by
  let xs : Fin 2 → Term n := Fin.cases f (Fin.cases t Fin.elim0)
  exact ternaryComp .ifZero Source.codeP (.zero 2) chooseRule xs
    (unaryComp .leftCode (.proj 0) xs (.equation (.proj 0 xs))) (.equation (.zero xs)) (.refl _)

def tagOpen (f t : Term n) : Proof Δ (.eq (.binary tagProgram f t) (hd (.unary .leftCode f))) := by
  let xs : Fin 2 → Term n := Fin.cases f (Fin.cases t Fin.elim0)
  exact firstEq (unaryComp .leftCode (.proj 0) xs (.equation (.proj 0 xs)))

def atFrame (k p d l : Term n) := frame (.binary .nodeCode k p) d l

def dispatchAt (f : Branches) {j : Nat} (lt : j < 11) (p d l a : Term n) :
    let x := atFrame (.numeral j) p d l
    Proof Δ (.eq (.binary (dispatch f 11 tagProgram) x a) (.binary (f j) x a)) := by
  let x := atFrame (.numeral j) p d l
  let xs : Fin 2 → Term n := Fin.cases x (Fin.cases a Fin.elim0)
  have left := pairFields.left (Γ := Δ) (.binary .nodeCode (.numeral j) p) (.binary .pairCode d l)
  have head := (mapOne .leftCode (mapOne .pred left)).eqTrans (headEq _ _)
  exact selected 11 f tagProgram xs lt ((tagOpen x a).eqTrans head)

def ruleAt {j : Nat} (lt : j < 11) (p d l t : Term n) :
    let x := atFrame (.numeral j) p d l
    Proof Δ (.eq (.binary rules x t) (.binary (checkerBranches j) x t)) := by
  let x := atFrame (.numeral j) p d l
  have left := pairFields.left (Γ := Δ) (.binary .nodeCode (.numeral j) p) (.binary .pairCode d l)
  have live := liveEq left.symmEq (nodeLive _ _)
  exact (checkerOpen x t).eqTrans ((passLive live).eqTrans (dispatchAt _ lt _ _ _ _))

end Script.Scan

end TimeTravelZF.Aux.Replay.Numeric.Internal
