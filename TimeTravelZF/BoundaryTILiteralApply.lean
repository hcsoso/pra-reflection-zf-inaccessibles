import TimeTravelZF.BoundaryTILiteralWidth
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
variable {q : Program 3} {i g d r : Term n} {o : Nat}

def denied (A : F) (i g : Term n) := deniedCtx (.unary (bodyCode A) i) g
def head (A : F) (g : Term n) := present g (tagTerm 8 (tagTerm 11 (val (form A))))
def insert (A : F) (i g r : Term n) :=
  let y := Term.unary (bodyCode A) i
  cutCell y g (cell A i (push y g)) r

def applyAt (A : F) (fit : A.obj ≤ o) (bound : Proof Δ (Internal.lower d (.numeral o)))
    (path : Includes (rule A) q) (cut : Includes cutRule q)
    (neg : Proof Δ (head A g)) (child : Proof Δ (Transfer.checked q d r (denied A i g))) :
    Proof Δ (Transfer.checked q d (insert A i g r) g) := by
  have l := check A path d (presentTail (.unary (bodyCode A) i) neg) (presentHead _ _)
  exact .conjIntro (TreeScan.cut cut (.conjLeft l) (.conjLeft child))
    (WidthScan.cut (width i A fit bound) (.conjRight l) (.conjRight child))

def applyCode (A : F) := Test.term (insert A (.var 0) (.var 1) (.var 2) (n := 3))

def run (A : F) (i g r : Term n) :
    Proof Δ (.eq (.ternary (applyCode A) i g r) (insert A i g r)) := by
  have e := Test.termEq (Δ := Δ) (input i g r) (insert A (.var 0) (.var 1) (.var 2))
  simp only [insert,cutCell,cell,numeral,unaryCell,Stock.cellTerm,tagTerm,clashCell,deniedCtx,
    TreeScan.push,val,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero,numberSubst] at e
  exact e

def applyLaw (q : Program 3) (o : Nat) (A : F) (i g r d : Term n) :=
  Formula.imp (Internal.lower d (.numeral o)) (.imp (head A g)
    (.imp (Transfer.checked q d r (denied A i g))
      (Transfer.checked q d (.ternary (applyCode A) i g r) g)))

def applyInPRA (A : F) (fit : A.obj ≤ o) (path : Includes (rule A) q)
    (cut : Includes cutRule q) :
    Proof (n := 0) [] (.all (.all (.all (.all (applyLaw q o A (.var 3) (.var 2) (.var 1) (.var 0)))))) := by
  repeat apply Proof.allIntro
  unfold applyLaw
  repeat apply Proof.impIntro
  refine Proof.conjIntro (TreeScan.transport (run A _ _ _) (.refl _) ?_)
    (WidthScan.change (run A _ _ _).symmEq (.refl _) ?_)
  · exact .conjLeft (applyAt A fit (.logical (.premise (.succ (.succ .zero)))) path cut
      (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))
  · exact .conjRight (applyAt A fit (.logical (.premise (.succ (.succ .zero)))) path cut
      (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))

end TimeTravelZF.Inaccessible.Induction.Transfer.Literal
