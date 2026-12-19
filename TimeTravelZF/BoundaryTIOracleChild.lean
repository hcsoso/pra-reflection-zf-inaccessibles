import TimeTravelZF.BoundaryTIOracle
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Answers
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n m : Nat} {Δ : List (Formula n)} {xs : List (Term n)}
variable {A B : Signed.Formula} {q r : Term n}

open Deduction.Permanent.Merge.Reserve.History (numberSubst)

def record (A : Signed.Formula) (key q r : Term n) (xs : List (Term n)) :=
  lookup key (fun e => reply xs q r e.sign e.body) 0 (table A)

theorem unpack (es : List Entry) (i : Nat) (key q r : Term n) (xs : List (Term n)) :
    (lookup (rise key) (outputs xs q) i es).instantiate r =
      lookup key (fun e => reply xs q r e.sign e.body) i es := by
  induction es generalizing i with
  | nil => rfl
  | cons e es ih =>
    have one := openReply xs q r e.sign e.body
    have rest := ih (i+1)
    unfold Formula.instantiate at one rest ⊢
    simp only [lookup,Formula.neg,Formula.subst,dropRise,numberSubst,outputs,one,rest]

def resultAt {e : Entry} {i : Nat} {key : Term n}
    (loc : (table A)[i]? = some e) (idx : Proof Δ (.eq key (.numeral i)))
    (ok : Proof Δ (record A key q r xs)) : Proof Δ (reply xs q r e.sign e.body) := by
  refine readRow (i := 0) (P := fun a => reply xs q r a.sign a.body) loc ?_ ok
  rw [Nat.zero_add]
  exact idx

def useAnswer {key : Term n} {R : Formula n}
    (valid : Proof Δ (truth A key xs)) (q : Term n)
    (run : Proof (record A (rise key) (rise q) (.var 0) (xs.map rise) :: Δ.map Formula.weaken)
      R.weaken) : Proof Δ R :=
  .exElim (.impElim (total A key q xs) valid) run

def positiveExists {i j : Nat}
    (atParent : (table A)[i]? = some ⟨true,.ex B⟩)
    (atChild : (table A)[j]? = some ⟨true,B⟩)
    (ok : Proof Δ (record A (.numeral i) q r xs)) :
    Proof Δ (truth A (.numeral j) (r :: xs)) :=
  inject atChild (resultAt atParent (.refl _) ok)

def negativeExists {i j : Nat}
    (atParent : (table A)[i]? = some ⟨false,.ex B⟩)
    (atChild : (table A)[j]? = some ⟨false,B⟩)
    (ok : Proof Δ (record A (.numeral i) q r xs)) :
    Proof Δ (truth A (.numeral j) (q :: xs)) :=
  inject atChild (resultAt atParent (.refl _) ok)

def flip {i j : Nat} {s : Bool}
    (atParent : (table A)[i]? = some ⟨s,.neg B⟩)
    (atChild : (table A)[j]? = some ⟨!s,B⟩)
    (ok : Proof Δ (record A (.numeral i) q r xs)) :
    Proof Δ (truth A (.numeral j) xs) :=
  inject atChild (resultAt atParent (.refl _) ok)

def pair {i j l : Nat} {C : Signed.Formula}
    (atParent : (table A)[i]? = some ⟨true,.conj B C⟩)
    (left : (table A)[j]? = some ⟨true,B⟩) (right : (table A)[l]? = some ⟨true,C⟩)
    (ok : Proof Δ (record A (.numeral i) q r xs)) :
    Proof Δ (.conj (truth A (.numeral j) xs) (truth A (.numeral l) xs)) := by
  have data := resultAt atParent (.refl _) ok
  exact .conjIntro (inject left (.conjLeft data)) (inject right (.conjRight data))

def fork {i j l : Nat} {C : Signed.Formula}
    (atParent : (table A)[i]? = some ⟨false,.conj B C⟩)
    (left : (table A)[j]? = some ⟨false,B⟩) (right : (table A)[l]? = some ⟨false,C⟩)
    (ok : Proof Δ (record A (.numeral i) q r xs)) :
    Proof Δ (.conj (.imp (.eq r .zero) (truth A (.numeral j) xs))
      (.imp (Formula.eq r .zero).neg (truth A (.numeral l) xs))) := by
  have data := resultAt atParent (.refl _) ok
  exact .conjIntro (.impIntro (inject left (.impElim (PRA.under _ (.conjLeft data)) assumeEq)))
    (.impIntro (inject right (.impElim (PRA.under _ (.conjRight data)) (.logical (.premise .zero)))))

end TimeTravelZF.Inaccessible.Induction.Answers
