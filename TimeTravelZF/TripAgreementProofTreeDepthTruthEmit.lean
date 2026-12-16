import TimeTravelZF.TripAgreementProofTreeDepthTruthReturn

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}
namespace Depth
open Library
open Reindex Lowering Placement Funding
open Cert.Vault.Special
variable {ctx xs ann refs stack trees ms cs pc : Term n} {R : Formula n}
open Exit Annotation
variable {driver : Program 4} {gate : Program 1}
open Track.Batch

open Inputs (pick)
open Library.Encode Source.Quote
variable {idx o m : Nat} {path : List Bool} {Γ : Ctx}

namespace Truth
open Library.Partial.Walk (code opened)
open Cert.Vault.Correspondence (agreement)

def ofAtom {j : Nat} (ne : j ≠ 11) (e : Proof Δ (.eq f (tagTerm j g)))
    (h : Proof Δ (holds w f)) : Proof Δ (entry w (tagTerm j g) x) :=
  .conjIntro (change (Cert.Vault.Frozen.codeEq (.refl _) e) h) (inactive ne)

def ofNumber {A : F} (e : Builds Δ (form (.exN A)) (tagTerm 11 g))
    (h : Proof Δ (witnessed w (val (form (.exN A))) x)) :
    Proof Δ (entry w (tagTerm 11 g) x) := by
  have src := Library.Partial.Walk.codeEq (Δ := Δ) w (.exN A)
  have initial : Proof Δ (holds w (val (form (.exN A)))) :=
    change src.symmEq (.conjIntro (inactive (by decide)) (inactive (by decide)))
  exact cast e (.refl _) (.conjIntro initial (.impIntro (PRA.under _ h)))

def calculate {a b : Num} {e : Aux.Equation}
    (old : Proof Δ (state log w ctx xs)) (same : Builds Δ (Encode.env Γ) ctx)
    (ok : e.check Γ a b = true) :
    Proof Δ (entry w (joinCode 6 (val (num a)) (val (num b))) Calc.unit) :=
  ofAtom (by decide) (Encode.tag 6 (Encode.join (Encode.ident _) (Encode.ident _)))
    (calculation (.conjRight old) same ok)

def nonzero {a : Num} {e : Aux.Equation}
    (old : Proof Δ (state log w ctx xs)) (same : Builds Δ (Encode.env Γ) ctx)
    (ok : (Tree.nonzero a e).check o m Γ = true) : Proof Δ R :=
  Library.Eval.impossible (equations (.conjRight old) same) ok

def sendZero {a : Num} (e : Proof Δ (.eq (value w a) .zero)) :
    Proof Δ (entry w (Calc.zeroTest (val (num a))) Calc.unit) :=
  ofAtom (by decide) (Encode.tag 6 (Encode.join (Encode.ident (num a)) (Encode.tag 1 Encode.zero)))
    (zeroCase e)

def sendPred {a : Num} (e : Proof Δ (nonzeroTerm (value w a))) :
    Proof Δ (entry w (tagTerm 11 (Calc.predBody (val (num a))))
      (Calc.witness (Calc.predValue w (val (num a))))) :=
  ofNumber (A := .numEq (subTerm nextVar a) (.succ (.var 0)))
    (Encode.tag 11 (Encode.tag 6 (Encode.join (Shift.quoted a).symmEq
      (Encode.tag 2 (Encode.tag 0 Encode.zero))))) (predCase e)

def sendGap {a b : Num} (old : Proof Δ (state log w ctx xs))
    (same : Builds Δ (Encode.env Γ) ctx) (hit : F.lt a b ∈ Γ) :
    Proof Δ (entry w (tagTerm 11 (Calc.gapBody (val (num a)) (val (num b))))
      (Calc.witness (Calc.difference w (val (num a)) (val (num b))))) :=
  ofNumber (A := .numEq (.add (subTerm nextVar a) (.succ (.var 0))) (subTerm nextVar b))
    (Encode.tag 11 (Encode.tag 6 (Encode.join
      (Encode.tag 3 (Encode.join (Shift.quoted a).symmEq (Encode.tag 2 (Encode.tag 0 Encode.zero))))
      (Shift.quoted b).symmEq))) (makeGap (less (comparison (.conjRight old) same hit)))

def sendLess {a b : Num} (old : Proof Δ (state log w ctx xs))
    (same : Builds Δ (Encode.env Γ) ctx) (hit : Aux.gap a b ∈ Γ) :
    Proof Δ (entry w (joinCode 7 (val (num a)) (val (num b))) Calc.unit) :=
  ofAtom (by decide) (Encode.tag 7 (Encode.join (Encode.ident _) (Encode.ident _)))
    (fromGap (.conjRight old) same hit)
end Truth
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
