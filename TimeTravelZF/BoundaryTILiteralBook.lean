import TimeTravelZF.BoundaryTILiteralApply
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

open TreeScan.Travel.Agreement Theory.Compile
variable {q : Program 3} {i g d r : Term n}

def context (U : Program 3) : List Book → Program 3
  | [] => U
  | b :: bs => context (nodeCode.apply₂ (Lowering.fixed 8 (constantP 3 (form b.bad))) U) bs

def contextAt {g : Term n} {U : Program 3} {ys : Fin 3 → Term n} (bs : List Book)
    (h : Proof Δ (.eq (.app U ys) g)) :
    Proof Δ (.eq (.app (context U bs) ys) (assumeAll g bs)) := by
  match bs with
  | [] => exact h
  | b :: bs =>
    exact contextAt (g := deniedCtx (ClosedUse.form b.bad) g) bs
      (binaryComp .nodeCode _ _ ys (fixedEq 8 (constPAt (form b.bad) ys)) h)
termination_by structural bs

def invoke (A : F) (bs : List Book) :=
  Transfer.compile (.proj 1) ((applyCode A).apply₃ (.proj 0) (context (.proj 1) bs) (.proj 2)) bs

def call (bs : List Book) (j : Fin bs.length) (A : F) (eq : (bs.get j).bad = A.exN)
    (path : Includes (rule A) q) (cut : Includes cutRule q)
    (child : Proof Δ (Transfer.checked (extend q bs) d r (denied A i (assumeAll g bs)))) :
    Proof Δ (Transfer.checked (extend q bs) d (.ternary (invoke A bs) i g r) g) := by
  have fit := (bs.get j).fits.1
  rw [eq,F.obj] at fit
  have neg := Transfer.find (Δ := Δ) bs j g
  rw [eq] at neg
  have opened := applyAt A fit (fitOfGap (zeroAdd d)) (retain path bs) (retain cut bs)
    ((mapTwo .contextMember (.refl _) (mapTwo .nodeCode (.refl (.numeral 8))
      (Encode.tag 11 (Encode.ident (form A))).symmEq)).eqTrans neg) child
  let ys := input i g r
  have ctx : Proof Δ (.eq (.app (.proj 1) ys) g) := .equation (.proj 1 ys)
  have compiled := (ternaryComp (applyCode A) (.proj 0) (context (.proj 1) bs) (.proj 2) ys
    (.equation (.proj 0 ys)) (contextAt bs ctx) (.equation (.proj 2 ys))).eqTrans (run A i _ r)
  exact Transfer.run bs (position q bs) (retain cut bs) ctx
    (.conjIntro (TreeScan.transport compiled (.refl _) (.conjLeft opened))
      (WidthScan.change compiled.symmEq (.refl _) (.conjRight opened)))

def lawAt (bs : List Book) (q : Program 3) (A : F) (i g r d : Term n) :=
  Formula.imp (Transfer.checked (extend q bs) d r (denied A i (assumeAll g bs)))
    (Transfer.checked (extend q bs) d (.ternary (invoke A bs) i g r) g)

def invokeInPRA (bs : List Book) (j : Fin bs.length) (A : F) (eq : (bs.get j).bad = A.exN)
    (path : Includes (rule A) q) (cut : Includes cutRule q) :
    Proof (n := 0) [] (.all (.all (.all (.all (lawAt bs q A (.var 3) (.var 2) (.var 1) (.var 0)))))) :=
  .allIntro (.allIntro (.allIntro (.allIntro (.impIntro
    (call bs j A eq path cut (.logical (.premise .zero)))))))

end TimeTravelZF.Inaccessible.Induction.Transfer.Literal
