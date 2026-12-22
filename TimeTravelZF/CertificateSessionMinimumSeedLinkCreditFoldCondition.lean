import TimeTravelZF.CertificateSessionMinimumSeedLinkCreditFoldLogic

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y a b d i : Term n}

open TreeScan.Travel.Inputs.Archive.Links (compatible sourceF)
open TreeScan.Travel.Inputs.Archive.Links.Cert.Vault.Correspondence (agreement)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (frameOf)
open Pattern (index up)
open Inaccessible.Induction.NumericBridge (quoted)

open TreeScan.Travel (fst snd)
open Target (unaryEq binaryEq)


open TreeScan.Travel.Agreement hiding project
open Walk (Action)
variable {t z : Term n}

open Template (Row Ambient pairMove)
open Template.Standard (Admissible)
variable {σ : Pattern.Slots n 2}

open Recover (ref)
open TreeScan (incBound withinFromSub extendBound)

open Fusion (admissible lifted)
open Script.Scan (nonzeroTerm liveEq)

open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs
variable {g : Term n}

namespace ArithmeticRead
variable {m : Nat} {xs : Fin m → Term n} {p q u v : Term n}
open TupleSyntax (arithmetic bin)

namespace Logic
open Translation (split)
variable {e : Term n} {back : Bool}

open Maximal (existsCode)
open Assembly (row)

namespace RootFold
open Machine hiding Frame Case change dispatch evaluate node down upEq atAnd atAtom atNeg atEx
open Uniform.Fields.Root (baseWidth)
open Uniform.Fields.Root.Scope (Atoms subFormula subEmit)
open Uniform.Fields.Root
set_option maxHeartbeats 1800000
open TreeScan.Travel (pair)
open Atomic (hd tl lhsAt rhsAt tag)
open Script.Scan (scopeValue)
open Bounds (inForm)
variable {r s k : Term n}

def condition (w g d _x _y a _i s p : Term n) :=
  Formula.imp (inForm (Descent.room w d) a)
    (.conj (.imp (.eq s .zero) (Scope.correct false w g d a p))
      (.imp (.eq s .one) (Scope.correct true w g d a p)))

def schema := condition (n := 9) (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)
  (.var 6) (.var 7) (.var 8)

theorem free : QuantifierFree schema :=
  .imp (.imp (.eq _ _) .falsum)
    (.conj (.imp (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.imp (.eq _ _) (.eq _ _)))))
      (.imp (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.imp (.eq _ _) (.eq _ _))))))

def inputs (w g d x y a i s p : Term n) : Fin 9 → Term n :=
  Fin.cases w (Fin.cases g (Fin.cases d (Fin.cases x (Fin.cases y (Fin.cases a (Fin.cases i (Fin.cases s (Fin.cases p Fin.elim0))))))))

def projectedInputs (r p : Term n) :=
  inputs (W₀ r) (G₀ r) (D₀ r) (X₀ r) (Y₀ r) (fst r) (I₀ r) (S₀ r) p

def argumentsEq (h : Fields Δ r w g d x y a i s) (p : Term n) (j : Fin 9) :
    Proof Δ (.eq (projectedInputs r p j) (inputs w g d x y a i s p j)) := by
  refine Fin.cases h.width (fun j => ?_) j
  refine Fin.cases h.context (fun j => ?_) j
  refine Fin.cases h.depth (fun j => ?_) j
  refine Fin.cases h.witness (fun j => ?_) j
  refine Fin.cases h.tuple (fun j => ?_) j
  refine Fin.cases h.source (fun j => ?_) j
  refine Fin.cases h.bound (fun j => ?_) j
  refine Fin.cases h.sign (fun j => ?_) j
  exact Fin.cases (.refl p) (fun j => Fin.elim0 j) j

theorem specialized (w g d x y a i s p : Term n) :
    schema.subst (inputs w g d x y a i s p) = condition w g d x y a i s p := by
  simp only [schema,condition,Scope.correct,invariant,baseWidth,checked,seq,arrow,cons,well,envOk,
    inForm,Bounds.valid,Bounds.fitsWidth,nonzeroTerm,Formula.neg,scopeValue,Descent.room,Formula.subst,
    subFormula,Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero,
    numberSubst,Term.subst]
  rfl

def testTemplate := schema.subst (projectedInputs (n := 2) (.var 0) (.var 1))
def accept := Test.code testTemplate

theorem testSub (r p : Term n) :
    testTemplate.subst (Scan.slots r p) = schema.subst (projectedInputs r p) := by
  unfold testTemplate
  rw [PRA.Specialize.formulaComp]
  apply congrArg (fun ρ => schema.subst ρ)
  funext j
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun k => Fin.elim0 k))))))))) j <;>
    simp only [projectedInputs,inputs,Fin.cases_zero,Fin.cases_succ,W₀,G₀,D₀,X₀,Y₀,I₀,S₀,state,
      Traverse.base,Traverse.context,Traverse.depth,Traverse.firstArg,Traverse.lastArg,
      fst,snd,Term.subst_unary,Term.subst] <;> rfl

def valid (r p : Term n) := Formula.eq (.binary accept r p) .one

theorem testFree : QuantifierFree testTemplate := PRA.Specialize.free _ free

def decode (h : Fields Δ r w g d x y a i s) (v : Proof Δ (valid r p)) :
    Proof Δ (condition w g d x y a i s p) := by
  have u := (Test.correct (Scan.slots r p) testFree).take v
  rw [testSub] at u
  have q := AnswerCode.Route.Compiler.transport free (argumentsEq h p) u
  rw [specialized] at q
  exact q

def encode (h : Proof Δ (condition (W₀ r) (G₀ r) (D₀ r) (X₀ r) (Y₀ r) (fst r) (I₀ r) (S₀ r) p)) :
    Proof Δ (valid r p) := by
  refine (Test.correct (Scan.slots r p) testFree).give ?_
  rw [testSub,projectedInputs,specialized]
  exact h

def recover (back : Bool) (h : Fields Δ r w g d x y a i (tag back)) (v : Proof Δ (valid r p))
    (ok : Proof Δ (inForm (Descent.room w d) a)) :
    Proof Δ (Scope.correct back w g d a p) := by
  have k := (decode h v).impElim ok
  cases back with
  | false => exact k.conjLeft.impElim (.refl _)
  | true => exact k.conjRight.impElim (.refl _)


end RootFold
end Logic

end ArithmeticRead

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path
