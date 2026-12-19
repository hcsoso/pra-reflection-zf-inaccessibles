import TimeTravelZF.BoundaryTIReaderRender
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer.Reader
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Library TreeScan.Library.Partial
variable {n : Nat} {Δ : List (Formula n)}
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs
open Source.Quote (form)
open Library.Encode (val)
open TreeScan.Travel.Agreement
open Literal (rep stepPair successorBody)
open Aux.Rows (vacant represents)
variable {q : Program 3} {i d g r : Term n}

open Script.Counter
open Script.Counter.Evaluation.Conflict (recursor)

def insert (i g r : Term n) :=
  cutCell (rep i 0) g r (useTree i (deniedCtx (rep i 0) g))

def program : Program 3 := Test.term (insert (.var 0) (.var 1) (.var 2))

def run (i g r : Term n) : Proof Δ (.eq (.ternary program i g r) (insert i g r)) := by
  have e := Test.termEq (Δ := Δ) (input i g r) (insert (.var 0) (.var 1) (.var 2))
  simp only [insert,cutCell,useTree,subFrame,script,recursor,unaryCell,Stock.cellTerm,
    deniedCtx,rep,Literal.numeral,tagTerm,TreeScan.push,joinCode,val,Term.subst_binary,
    Term.subst_unary,Term.subst_zero,Term.subst_one,numberSubst] at e
  exact e

def cut (q : Program 3) (bound : Proof Δ (Internal.lower d .one))
    (pos : Proof Δ (present g (rendered (Numerals.num i))))
    (child : Proof Δ (Transfer.checked (scanner q) d r (push (rep i 0) g))) :
    Proof Δ (Transfer.checked (scanner q) d (.ternary program i g r) g) := by
  have h := useNumeral q bound (presentTail _ pos) (presentHead _ _)
  have e := run (Δ := Δ) i g r
  exact .conjIntro (TreeScan.transport e (.refl g)
    (TreeScan.cut (rules q).cut (.conjLeft child) (.conjLeft h)))
    (WidthScan.change e.symmEq (.refl d)
      (WidthScan.cut (repFit i bound) (.conjRight child) (.conjRight h)))

def law (q : Program 3) (i g r d : Term n) :=
  Formula.imp (Internal.lower d .one) (.imp (present g (rendered (Numerals.num i)))
    (.imp (Transfer.checked (scanner q) d r (push (rep i 0) g))
      (Transfer.checked (scanner q) d (.ternary program i g r) g)))

def transferInPRA (q : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (law q (.var 3) (.var 2) (.var 1) (.var 0)))))) :=
  .allIntro (.allIntro (.allIntro (.allIntro (.impIntro (.impIntro (.impIntro
    (cut q (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise (.succ .zero)))
      (.logical (.premise .zero)))))))))

end TimeTravelZF.Inaccessible.Induction.Transfer.Reader
