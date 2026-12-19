import TimeTravelZF.BoundaryTILiteralStep
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer.Literal
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Library TreeScan.Library.Partial
variable {n : Nat} {Δ : List (Formula n)}
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs
open Source.Quote (form)
open Library.Encode (val)

open TreeScan.Travel.Agreement
open Aux.Rows (represents)

theorem pure (i j : Term n) (A : ZF.Formula) :
    formula i 0 (F.embed A) = formula j 0 (F.embed A) := by
  induction A <;> simp only [F.embed,formula, *]

def unchanged (i : Term n) (A : ZF.Formula) :
    Proof Δ (.eq (val (form (F.embed A))) (formula i 0 (F.embed A))) := by
  rw [pure i (.numeral 0) A]
  have e := instanceQuote (Δ := Δ) 0 (F.embed A)
  rw [F.instN,substEmbed] at e
  exact e

def rep (i : Term n) (x : Nat) :=
  tagTerm 10 (joinCode 9 (joinCode 5 (numeral i) .zero) (val (form (sameAt (x+1) 0))))

def plain (i : Term n) (x : Nat) :
    Proof Δ (.eq (rep i x) (formula i 0 (represents (.var 0) x))) := by
  have e : Proof Δ (.eq (val (form (sameAt (x+1) 0))) (formula i 0 (sameAt (x+1) 0))) := by
    unfold sameAt
    exact unchanged i _
  exact mapTwo .nodeCode (.refl (.numeral 10))
    (mapTwo .nodeCode (.refl (.numeral 9)) (mapTwo .pairCode (.refl _) e))

def increment (i : Term n) (x : Nat) :
    Proof Δ (.eq (rep (.unary .succ i) x) (formula i 0 (represents (.succ (.var 0)) x))) := by
  have e : Proof Δ (.eq (val (form (sameAt (x+1) 0))) (formula i 0 (sameAt (x+1) 0))) := by
    unfold sameAt
    exact unchanged i _
  have a := mapTwo .nodeCode (Proof.refl (Δ := Δ) (.numeral 5))
    (mapTwo .pairCode (succ i) (.refl .zero))
  exact mapTwo .nodeCode (.refl (.numeral 10))
    (mapTwo .nodeCode (.refl (.numeral 9)) (mapTwo .pairCode a e))

def successorAt (i : Term n) :
    Proof Δ (.eq (val (form (Rows.successor 1 0))) (formula i 0 (Rows.successor 1 0))) :=
  unchanged i (ZF.Bisimulation.templates.translate (ZF.Omega.successor 0 1))

def member {a b g : Term n} (e : Proof Δ (.eq a b)) (h : Proof Δ (present g a)) :
    Proof Δ (present g b) :=
  (mapTwo .contextMember (.refl g) e.symmEq).eqTrans h

def advance {q : Program 3} {i g d : Term n}
    (rules : ObjectRules q) (split : Includes splitRule q) (path : Includes (rule successorBody) q)
    (bound : Proof Δ (Internal.lower d (.numeral 2))) (neg : Proof Δ (head successorBody g))
    (l : Proof Δ (present g (rep i 0)))
    (r : Proof Δ (present g (val (form (Rows.successor 1 0)))))
    (s : Proof Δ (present g (tagTerm 8 (rep (.unary .succ i) 1)))) :
    Proof Δ (Transfer.checked q d (.binary stepPair.full i g) g) := by
  have h := stepPair.prove (Δ := Δ) (by change successorBody.obj ≤ 2; decide) rules split path i g d
  have a := Proof.impElim (Proof.impElim h bound) neg
  have b := Proof.impElim a (member (plain i 0) l)
  have c := Proof.impElim b (member (successorAt i) r)
  exact .impElim c (member (mapTwo .nodeCode (.refl (.numeral 8)) (increment i 1)) s)

end TimeTravelZF.Inaccessible.Induction.Transfer.Literal
