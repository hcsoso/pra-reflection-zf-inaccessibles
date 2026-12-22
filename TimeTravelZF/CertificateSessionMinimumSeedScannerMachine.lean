import TimeTravelZF.CertificateSessionMinimumSeedScannerIteration
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.CompileTerm.Checked
open Program PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Agreement hiding project
open Script.Scan (nonzeroTerm liveEq needLive needOne)
open Indexed (X W fetch scan)
open Descent (source depth normalize give take)
open TreeScan.Travel.Inputs.Test (correct)
variable {n : Nat} {Δ : List (Formula n)} {x y z a b w m i d v : Term n}
variable {s f g : Program 2}
set_option maxHeartbeats 650000
open Lifting (appShape appParts appBound termCases classify count listEq listTail moveCount)

open ClaimCode.Path (vectorCons vectorNil vectorMove appMove)
open TreeScan.Travel (cat catCons catNil fst snd)
open Walk (Action)
variable {p t u r : Term n}

open TreeScan.Travel (snoc snocNil snocCons pair size)
open Template (Row pairMove)
variable {g₀ : Term n}
namespace Eval
open Cursor (tree index memory)

def inputs (w g₀ i : Term n) := Formula.conj (envOk w g₀) (lower w (.unary .succ i))
def projTest := inputs (.var (n := 3) 0) (.var 1) (.var 2)
def projRow := projectionRow
  (show Proof [projTest] projTest from .logical (.premise .zero)).conjLeft
  (show Proof [projTest] projTest from .logical (.premise .zero)).conjRight
def l := Program.leftCode.apply₁ W
def rctx := Program.rightCode.apply₁ W
def projectP := projRow.programOf.apply₃ l rctx (rhs X)
def branches : Arguments 2 7 :=
  let xs := rhs (rhs (rhs X))
  .cons (Lists.size.apply₁ xs) (.cons l (.cons rctx (.cons (lhs (rhs X))
    (.cons (lhs (rhs (rhs X))) (.cons xs (.cons (.proj 1) .nil))))))
def appP := Program.comp (.recNat Cursor.init.programOf Cursor.step.programOf) branches
def code := Program.ifZero.apply₃ (lhs X) projectP appP
def cert (w g₀ x : Term n) := Term.binary (scan code) x (pair w g₀)
def result (w g₀ x : Term n) := Assembly.checked (cert w g₀ x) w g₀ (equals (call w x) x)

def widthRead (x w g₀ : Term n) : Proof Δ (gets code l x (pair w g₀) w) :=
  (unaryComp .leftCode _ _ (depthAt _ _ _)).eqTrans (pairFields.left w g₀)

def ctxRead (x w g₀ : Term n) : Proof Δ (gets code rctx x (pair w g₀) g₀) :=
  (unaryComp .rightCode _ _ (depthAt _ _ _)).eqTrans (pairFields.right w g₀)

def variableCase (h : Proof Δ (envOk w g₀)) (lt : Proof Δ (lower w (.unary .succ i))) :
    Proof Δ (result w g₀ (reference i)) := by
  let σ := env code (reference i) (pair w g₀)
  have src := sourceAt (Δ := Δ) code (reference i) (pair w g₀)
  have e := (unfoldAt code _ _).eqTrans (takeZero _ _ appP σ (MP.left src)
    (ternaryComp projRow.programOf _ _ _ σ (widthRead _ _ _) (ctxRead _ _ _) (MP.right src)))
  let ρ : Fin 3 → Term n := Fin.cases w (slots g₀ i)
  have v : Proof Δ (projTest.subst ρ) := by
    simp only [projTest,inputs,envOk,lower,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one]
    exact .conjIntro h lt
  have chk := projRow.runAt ρ v
  simp only [equals,call,RootCode.application,appCode,reference,out,cons,Term.subst_binary,
    Term.subst_unary,Term.subst_one,Term.subst_zero] at chk
  exact (mapOne (course Base.proofStep) e).eqTrans chk

def applyRead (w g₀ a b x : Term n) :
    Proof Δ (.eq (cert w g₀ (tree a b x))
      (Cursor.build w g₀ a b x (memory code w g₀ a b x) (size x))) := by
  let σ := env code (tree a b x) (pair w g₀)
  have src := sourceAt (Δ := Δ) code (tree a b x) (pair w g₀)
  have args := MP.right (MP.right (MP.right src))
  refine (unfoldAt code _ _).eqTrans (takeSucc _ projectP appP σ (MP.left src) ?_)
  refine Proof.replaceArgs (f := .recNat Cursor.init.programOf Cursor.step.programOf)
    (xs := argumentTerms σ branches)
    (ys := Fin.cases (size x) (Cursor.params w g₀ a b x (memory code w g₀ a b x)))
    (.equation (.comp _ branches σ)) ?_
  intro j
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
    (Fin.cases ?_ (Fin.cases ?_ (fun a => Fin.elim0 a))))))) j
  · exact unaryComp Lists.size _ _ args
  · exact widthRead _ _ _
  · exact ctxRead _ _ _
  · exact MP.left (MP.right src)
  · exact MP.left (MP.right (MP.right src))
  · exact args
  · exact tableAt _ _
end Eval
end TimeTravelZF.Arithmetic.Certificate.CompileTerm.Checked
