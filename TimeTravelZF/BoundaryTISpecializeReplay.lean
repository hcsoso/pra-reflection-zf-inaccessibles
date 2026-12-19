import TimeTravelZF.BoundaryTISpecializeDispatch
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer.Specialize
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Library TreeScan.Library.Partial
variable {n : Nat} {Δ : List (Formula n)}
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs
open Source.Quote (form)
open Library.Encode (val)
open NumericBridge (frameOf)
open Source.Quote (num)
open Literal (numeral protect)
variable {w g : Term n}

open TreeScan.Travel TreeScan.Travel.Agreement
open Inputs.Archive Inputs.Archive.Links
open Inputs.Archive.Links.Cert.Vault.Correspondence (agreement)
variable {u f x c v : Term n} {xs : List (Term n)}

variable {k l : Nat} {q : Program 3} {A : Signed.Formula}

def replay (h : Proof Δ (enabled (rule A k l) q x g))
    (same : Proof Δ (compatible (tagTerm 11 (principal A k l (saved k l x))) (tagTerm 11 f)))
    (link : Proof Δ (agreement w v (tagTerm 11 (principal A k l (saved k l x))) (tagTerm 11 f))) :
    let y := instanceAt A k l (saved k l x) (Literal.read x)
    Proof Δ (.conj (accepts A k l x g) (.conj (compatible y f)
      (agreement w (Env.extended true v (Literal.read x)) y f))) := by
  have a := binder (Δ := Δ) w (saved k l x) (schema A k l) (Literal.read x)
  have b := Fusion.Form.openBoth (Literal.read x) link
  have c := shape (Δ := Δ) (Literal.read x :: saved k l x) (saved k l x) 0 1 (schema A k l)
  exact .conjIntro (inspect A h)
    (.conjIntro (Links.join c (Signature.unbindNumber same)) (a.eqTrans b))

def replayLaw (q : Program 3) (A : Signed.Formula) (k l : Nat) (x g w v f : Term n) :=
  let p := tagTerm 11 (principal A k l (saved k l x))
  let r := tagTerm 11 f
  let y := instanceAt A k l (saved k l x) (Literal.read x)
  Formula.imp (enabled (rule A k l) q x g)
    (.imp (compatible p r) (.imp (agreement w v p r)
      (.conj (accepts A k l x g) (.conj (compatible y f)
        (agreement w (Env.extended true v (Literal.read x)) y f)))))

def replayInPRA (q : Program 3) (A : Signed.Formula) (k l : Nat) :
    Proof (n := 0) [] (Formula.close 5
      (replayLaw q A k l (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))) := by
  refine Proof.close (.impIntro (.impIntro (.impIntro ?_)))
  exact replay (A := A) (k := k) (l := l) (q := q) (x := .var 4) (g := .var 3)
    (w := .var 2) (v := .var 1) (f := .var 0)
    (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))


end TimeTravelZF.Inaccessible.Induction.Transfer.Specialize
