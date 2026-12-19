import TimeTravelZF.BoundaryTILiteralQuote
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer.Literal
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Library TreeScan.Library.Partial
variable {n : Nat} {Δ : List (Formula n)}

open Source.Quote (form)
open Library.Encode (val)
open Library.Partial.Walk

def promise (A B : F) (w g : Term n) :=
  Formula.eq (Walk.code w (val (form (.exN A)))) (Walk.code g (val (form (.exN B))))

def reply (A B : F) (w g i : Term n) :=
  Formula.conj (.eq (.binary numberAt w (numeral i)) i)
    (.eq (Walk.code w (formula i 0 A)) (Walk.code (Env.extended true g i) (val (form B))))

def replay (A B : F) (w g i : Term n) (link : Proof Δ (promise A B w g)) :
    Proof Δ (reply A B w g i) :=
  .conjIntro (atFrame i w) (Literal.returnBody i link)

def replayInPRA (A B : F) :
    Proof (n := 0) [] (.all (.all (.all (.imp (promise A B (.var 2) (.var 1))
      (reply A B (.var 2) (.var 1) (.var 0)))))) :=
  .allIntro (.allIntro (.allIntro (.impIntro
    (replay A B _ _ _ (.logical (.premise .zero))))))

def replayQuoted (A B : F) (w g : Term n) (k : Nat) (link : Proof Δ (promise A B w g)) :
    Proof Δ (.eq (Walk.code w (val (form (A.instN (Rows.count k)))))
      (Walk.code (Env.extended true g (.numeral k)) (val (form B)))) :=
  (mapTwo (Walk.run true) (instanceQuote k A) (.refl _)).eqTrans
    (.conjRight (replay A B w g (.numeral k) link))

end TimeTravelZF.Inaccessible.Induction.Transfer.Literal
