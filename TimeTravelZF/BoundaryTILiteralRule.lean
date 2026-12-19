import TimeTravelZF.BoundaryTILiteralGate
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
variable {q : Program 3} {x g i : Term n}

def rule (A : F) := (gateCode A).apply₂ current contextP

def ruleEq (A : F) (x l r : Term n) (h : Proof Δ (.eq (ctx x) g)) :
    Proof Δ (.eq (.ternary (rule A) x l r) (.binary (gateCode A) x g)) :=
  binaryComp _ _ _ (input x l r) (currentEq x l r) ((readCtx (currentEq x l r)).eqTrans h)

def check (A : F) (path : Includes (rule A) q) (d : Term n)
    (neg : Proof Δ (present g (tagTerm 8 (tagTerm 11 (val (form A))))))
    (pos : Proof Δ (present g (.unary (bodyCode A) i))) :
    Proof Δ (Transfer.checked q d (cell A i g) g) := by
  refine .conjIntro (cellIntro path ?_) (WidthScan.terminal (j := 9) _ _ _ _ _ _
    (by decide) (by decide) (by decide) (by decide) (by decide))
  exact (ruleEq A _ _ _ (cellContext _ _ _ _ _)).eqTrans (introduce A neg pos)

def inspect (A : F) (h : Proof Δ (enabled (rule A) q x g)) :
    Proof Δ (accepts A x g) :=
  (detect A x g).take ((ruleEq A x _ _ (.conjLeft h)).symmEq.eqTrans (.conjRight h))

def output (A B : F) (x g w v : Term n) :=
  Formula.conj (accepts A x g)
    (.eq (Walk.code w (.unary (bodyCode A) (read x)))
      (Walk.code (Env.extended true v (read x)) (val (form B))))

def recover (A B : F) (w v : Term n) (h : Proof Δ (enabled (rule A) q x g))
    (link : Proof Δ (promise A B w v)) :
    Proof Δ (output A B x g w v) :=
  .conjIntro (inspect A h)
    ((mapTwo (Walk.run true) (compile A _) (.refl _)).eqTrans
      (returnBody (A := A) (B := B) (w := w) (g := v) (read x) link))

def inspectInPRA (A B : F) (q : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all
      (.imp (enabled (rule A) q (.var 3) (.var 2))
        (.imp (promise A B (.var 1) (.var 0))
          (output A B (.var 3) (.var 2) (.var 1) (.var 0)))))))) :=
  .allIntro (.allIntro (.allIntro (.allIntro (.impIntro (.impIntro
    (recover A B _ _ (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))))))

def checkInPRA (A : F) (q : Program 3) (path : Includes (rule A) q) :
    Proof (n := 0) [] (.all (.all (.all
      (.imp (present (.var 2) (tagTerm 8 (tagTerm 11 (val (form A)))))
        (.imp (present (.var 2) (.unary (bodyCode A) (.var 1)))
          (Transfer.checked q (.var 0) (cell A (.var 1) (.var 2)) (.var 2))))))) :=
  .allIntro (.allIntro (.allIntro (.impIntro (.impIntro
    (check A path _ (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))))

end TimeTravelZF.Inaccessible.Induction.Transfer.Literal
