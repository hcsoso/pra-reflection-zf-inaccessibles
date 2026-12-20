import TimeTravelZF.CertificateReflection

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Scan
open PRLogic PRA Program Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n : Nat} {Δ : List (Formula n)} {w g a b p : Term n}

def cons (x y : Term n) := Term.binary .nodeCode x y
def seq (w g a : Term n) := cons w (cons g a)
def arrow (a b : Term n) := cons (.numeral 3) (cons a b)
def introCode (p : Term n) := cons (.numeral 2) p

def predLiteral (j : Nat) :
    Proof Δ (.eq (.unary .pred (.numeral j)) (.numeral (j-1))) := by
  cases j with
  | zero => exact predZero
  | succ j => exact predSucc _

def subtract (i j : Nat) :
    Proof Δ (.eq (.binary .sub (.numeral i) (.numeral j)) (.numeral (i-j))) := by
  induction j with
  | zero => exact subZero _
  | succ j ih =>
    rw [← Nat.sub_sub]
    exact (subSucc _ _).eqTrans ((mapOne .pred ih).eqTrans (predLiteral _))

def tagTest (j : Nat) := gate (tailP.apply₁ (.proj 0)) (constNat 2 j) (constNat 2 1)
def slots (x t : Term n) : Fin 2 → Term n := Fin.cases x (Fin.cases t Fin.elim0)

def tagEq (i j : Nat) (p t : Term n) :
    Proof Δ (.eq (.app (tagTest j) (slots (cons (.numeral i) p) t))
      (.numeral (if i = j then 1 else 0))) := by
  let xs := slots (cons (.numeral i) p) t
  have key := (unaryComp tailP (.proj 0) xs
    (Proof.equation (Δ := Δ) (.proj 0 xs))).eqTrans (pairFields.tailNode (.numeral i) p)
  split
  next e => subst j; exact gateIntro key (constantAt _ xs) (.refl _) (constantAt 1 xs)
  next ne =>
    refine (gateEquation _ _ _ xs key (constantAt j xs)).eqTrans ?_
    have e := subtract (Δ := Δ) i j
    have d := subtract (Δ := Δ) j i
    cases h : i-j with
    | succ u =>
      rw [h] at e
      exact (mapThree .ifZero e (.refl _) (.refl _)).eqTrans (succBranch _ _ _)
    | zero =>
      rw [h] at e
      cases h' : j-i with
      | zero => omega
      | succ v =>
        rw [h'] at d
        exact (mapThree .ifZero e (.refl _) (.refl _)).eqTrans ((zeroBranch _ _).eqTrans
          ((mapThree .ifZero d (.refl _) (.refl _)).eqTrans (succBranch _ _ _)))

def discharge : Program 1 :=
  let ctx := tailP.apply₁ headP
  let body := headP.apply₁ headP
  let result := nodeCode.apply₂ (constNat 1 3)
    (nodeCode.apply₂ (tailP.apply₁ ctx) body)
  ifZero.apply₃ ctx (.zero 1)
    (nodeCode.apply₂ tailP (nodeCode.apply₂ (headP.apply₁ ctx) result))

def dischargeEq (w g a b : Term n) :
    Proof Δ (.eq (.unary discharge (seq w (cons a g) b)) (seq w g (arrow a b))) := by
  let xs : Fin 1 → Term n := Fin.cases (seq w (cons a g) b) Fin.elim0
  have width : Proof Δ (.eq (.app tailP xs) w) := pairFields.tailNode _ _
  have data : Proof Δ (.eq (.app headP xs) (cons (cons a g) b)) := pairFields.headNode _ _
  have ctx := (unaryComp tailP headP xs data).eqTrans (pairFields.tailNode _ _)
  have body := (unaryComp headP headP xs data).eqTrans (pairFields.headNode _ _)
  have first := (unaryComp tailP _ xs ctx).eqTrans (pairFields.tailNode _ _)
  have rest := (unaryComp headP _ xs ctx).eqTrans (pairFields.headNode _ _)
  unfold discharge
  refine takeSucc _ _ _ xs (ctx.eqTrans (nodeEq _ _)) ?_
  exact binaryComp .nodeCode _ _ xs width (binaryComp .nodeCode _ _ xs rest
    (binaryComp .nodeCode _ _ xs (constantAt 3 xs) (binaryComp .nodeCode _ _ xs first body)))

def withIntro (other : Program 2) :=
  ifZero.apply₃ (tagTest 2) other (discharge.apply₁ child)

variable (other : Program 2)
def introduce (h : Proof Δ (.eq (read (withIntro other) p) (seq w (cons a g) b))) :
    Proof Δ (.eq (read (withIntro other) (introCode p)) (seq w g (arrow a b))) := by
  let f := step (withIntro other)
  let x := introCode p
  let t := Term.unary (table f) x
  let xs := slots x t
  have i : Proof Δ (.eq (.app (.proj 0) xs) x) := .equation (.proj 0 xs)
  have j : Proof Δ (.eq (.app (.proj 1) xs) t) := .equation (.proj 1 xs)
  have arg := (unaryComp headP _ xs i).eqTrans (pairFields.headNode _ _)
  have old := (ternaryComp .readTable _ _ _ xs i j arg).eqTrans
    ((TreeScan.readBelow f (nodeRightGap _ _)).eqTrans h)
  refine (Unary.courseEq f x).eqTrans (takeZero tag (withIntro other) _ xs (tagEq 2 4 p t) ?_)
  exact takeSucc (tagTest 2) other (discharge.apply₁ child) xs (tagEq 2 2 p t)
    ((unaryComp discharge child xs old).eqTrans (dischargeEq w g a b))

def closeImplication (h : Proof Δ (.eq (read (withIntro other) p) (seq w (cons a .zero) b))) :
    Proof Δ (Generalize.valid (check (withIntro other)) .zero
      (wrapped w (arrow a b)) (wrapped w (introCode p))) :=
  .impElim (Generalize.close _ (rule (withIntro other)) w _ _) (accept _ (introduce other h))

end TimeTravelZF.Arithmetic.Certificate.Scan