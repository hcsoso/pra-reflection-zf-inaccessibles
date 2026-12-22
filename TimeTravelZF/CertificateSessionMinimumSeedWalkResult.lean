import TimeTravelZF.CertificateSessionMinimumSeedWalkCases
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.SeedDenotation.FormLink
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan (tagTerm joinCode)
open Template (Row pairMove)
open ClaimCode.Path (fromEnv)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open SourceProgram.Checked (normalized combine)
variable {n : Nat} {Δ : List (Formula n)} {w g r s u v d a b c e x y : Term n}
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200

open SourceProgram (value valueOk)
open SourceProgram.Checked.AllowanceRead (target)
open TermLink (raiseMove raiseTag raisePair raiseOk standardTag standardMove)
open Bounds (inForm inAtom inTerm)
open Translation (split)
open Script.Scan (needLive)
variable {m : Term n}

open SeedDescent.DepthFold (Check Blueprint Contract four)
open TreeScan.Travel (fst snd)
open ClaimCode.Matching (numbers)
variable {p q : Term n}

namespace Task
open TreeScan.Travel.Inputs (Annotation.transport)

def result (m g u r s x p : Term n) :=
  Formula.imp (.conj (.conj (envOk (wide m) g)
    (.conj (expression (wide m) u) (.conj (expression (wide m) r) (expression (wide m) s))))
    (inForm (Descent.room m .zero) x))
    (checked p (wide m) g (goal r s u (numbers (Uniform.Fields.Root.frame m)) .zero x))

def schema : Formula 7 := result (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)

theorem plain : QuantifierFree schema :=
  .imp (.conj (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))))
    (.imp (.eq _ _) .falsum)) (.eq _ _)

theorem readSchema (m g u r s x p : Term n) :
    schema.subst (args m g u r s x p) = result m g u r s x p := by
  simp only [schema,result,checked,seq,envOk,expression,inForm,Bounds.valid,Bounds.fitsWidth,
    Script.Scan.nonzeroTerm,Script.Scan.scopeValue,Descent.room,Formula.neg,subGoal,wide,
    ClaimCode.Matching.Rebuild.subNumbers,Uniform.Fields.Root.frame,Uniform.Fields.Root.subVec,
    Formula.subst,Pattern.substCons,Term.subst_ternary,Term.subst_binary,Term.subst_unary,
    Term.subst_zero,Term.subst_one]
  rfl

def packed (g u r s : Term n) := TreeScan.Travel.pair g (TreeScan.Travel.pair u (TreeScan.Travel.pair r s))
def emit (m g u r s x : Term n) :=
  blueprint.rules.form (TreeScan.Travel.pair m (packed g u r s)) .zero x

def readResult (ok : Proof Δ (Uniform.admissible m x)) (g u r s : Term n) :
    Proof Δ (result m g u r s x (emit m g u r s x)) := by
  let l := packed g u r s
  let t := TreeScan.Travel.pair m l
  let p := emit m g u r s x
  have h : Proof Δ ((test .form).accepts t .zero x p) := casesProof.produce l ok
  rw [atTest] at h
  have a : Proof Δ (result (fst t) (ctx t) (old t) (left t) (right t) x p) := h
  rw [← readSchema] at a ⊢
  have b : Proof Δ (.eq (snd t) l) := pairFields.right _ _
  have c := (mapOne .rightCode b).eqTrans (pairFields.right g (TreeScan.Travel.pair u (TreeScan.Travel.pair r s)))
  have e := (mapOne .rightCode c).eqTrans (pairFields.right u (TreeScan.Travel.pair r s))

  have eqs : ∀ i, Proof Δ (.eq (args (fst t) (ctx t) (old t) (left t) (right t) x p i)
      (args m g u r s x p i)) :=
    Fin.cases (pairFields.left _ _) (Fin.cases ((mapOne .leftCode b).eqTrans (pairFields.left _ _))
      (Fin.cases ((mapOne .leftCode c).eqTrans (pairFields.left _ _))
      (Fin.cases ((mapOne .leftCode e).eqTrans (pairFields.left _ _))
      (Fin.cases ((mapOne .rightCode e).eqTrans (pairFields.right _ _))
      (Fin.cases (.refl _) (Fin.cases (.refl _) (fun i => Fin.elim0 i)))))))
  exact TreeScan.Travel.Inputs.Annotation.transport plain eqs a

def rootRow (ok : Proof Δ (Uniform.admissible m x)) (env : Proof Δ (envOk (wide m) g))
    (hu : Proof Δ (expression (wide m) u)) (hr : Proof Δ (expression (wide m) r))
    (hs : Proof Δ (expression (wide m) s)) :
    Row Δ (wide m) g (goal r s u (numbers (Uniform.Fields.Root.frame m)) .zero x) :=
  ⟨_,(readResult ok g u r s).impElim
    (.conjIntro (.conjIntro env (.conjIntro hu (.conjIntro hr hs)))
      (Descent.widen (addZero m).symmEq (Bounds.initial ok)))⟩

end Task
end TimeTravelZF.Arithmetic.Certificate.SeedDenotation.FormLink
