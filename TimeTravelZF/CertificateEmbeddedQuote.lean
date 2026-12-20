import TimeTravelZF.CertificateTupleScript

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.EmbeddedCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y : Term n}

open Inaccessible.Induction.Transfer TreeScan
open TreeScan.Library.Encode (val)
abbrev P := Program 2
open SourceProgram (tagged taggedEq paired pairedEq tagCode pairCodeOf tagEq mkEq literal literalEq)
open Aux ZF.Bisimulation
open Script.Counter (matrixCode block bindRev omegaCode)

def step :=
  let fields := paired (literal.apply₁ Target.l) (literal.apply₁ Target.r)
  let pair := paired (fetch Target.l W) (fetch Target.r W)
  choose 0 (tagged 0 fields) (choose 1 (tagged 1 fields)
    (choose 2 (tagged 8 (fetch Target.raw W))
      (choose 3 (tagged 9 pair) (tagged 10 (fetch Target.raw W)))))
def shape := scan step
def S (x : Nat) := atKey step x 0

theorem nodeEq (j x : Nat) :
    S (node j x) =
      if j = 0 then tagCode 0 (pairCodeOf (program (Source.Quote.lit (unpair x).1)) (program (Source.Quote.lit (unpair x).2)))
      else if j = 1 then tagCode 1 (pairCodeOf (program (Source.Quote.lit (unpair x).1)) (program (Source.Quote.lit (unpair x).2)))
      else if j = 2 then tagCode 8 (S x)
      else if j = 3 then tagCode 9 (pairCodeOf (S (unpair x).1) (S (unpair x).2))
      else tagCode 10 (S x) := by
  obtain ⟨a,b,rfl⟩ : ∃ a b, x = Coding.pair a b := ⟨_,_,(pair_unpair _).symm⟩
  unfold S
  rw [evalScan]
  change (choose 0 _ (choose 1 _ (choose 2 _ (choose 3 _ _)))).eval
    (Indexed.env step _ _) = _
  simp only [choice,taggedEq,pairedEq,app₁,Target.leftAt,Target.rightAt,previous,
    previousL,previousR,unpair_pair,literalEq]

theorem shapeEq (B : ZF.Formula) :
    S B.code = program (Source.Quote.form (F.embed B)) := by
  induction B with
  | eq i j =>
    simp only [ZF.Formula.code,nodeEq,unpair_pair,↓reduceIte,mkEq]
    exact tagEq 0 _
  | mem i j =>
    simp only [ZF.Formula.code,nodeEq,unpair_pair,reduceCtorEq,↓reduceIte,mkEq]
    exact tagEq 1 _
  | neg b ih => simp only [ZF.Formula.code,nodeEq,ih,reduceCtorEq,↓reduceIte]; exact tagEq 8 _
  | conj a b l r =>
    simp only [ZF.Formula.code,nodeEq,unpair_pair,l,r,reduceCtorEq,↓reduceIte,mkEq]
    exact tagEq 9 _
  | ex b ih => simp only [ZF.Formula.code,nodeEq,ih,reduceCtorEq,↓reduceIte]; exact tagEq 10 _

def symbol := shape.apply₂ (.proj 0 : Program 1) (.zero 1)
def interpreted := symbol.apply₁ (Source.translate templates)
theorem symbolEq (A : ZF.Formula) :
    symbol.eval (Fin.cases A.code Fin.elim0) = program (Source.Quote.form (F.embed A)) :=
  (SourceProgram.rootEval shape A.code).trans (shapeEq A)
theorem interpretedEq (A : ZF.Formula) :
    interpreted.eval (Fin.cases A.code Fin.elim0) =
      program (Source.Quote.form (Inaccessible.Theory.Compile.interpreted A)) := by
  rw [interpreted,app₁,Source.eval_translate]
  exact symbolEq _

def leastZF := (formulaRename (.proj 1)).apply₂ (fixedZF 1 (ZF.Omega.leastInductive 0)) (.proj 0)
theorem leastEq (m : Nat) :
    leastZF.eval (Fin.cases m Fin.elim0) = (ZF.Omega.leastInductive m).code := by
  rw [leastZF,app₂,eval_fixedZF]
  change (formulaRename (.proj 1)).eval (two (ZF.Omega.leastInductive 0).code m) = _
  rw [eval_formulaRename]
  exact congrArg ZF.Formula.code (show (ZF.Omega.leastInductive 0).rename
    (fun j => (proj 1).eval (two j m)) = ZF.Omega.leastInductive m from rfl)

def least := interpreted.apply₁ leastZF
def matrix := interpreted.apply₁ (ArithmeticTranslation.bodyAt valuePair)
def sameP := symbol.apply₁ (Source.atomP ZF.Bisimulation.same)
theorem leastValue (m : Nat) :
    least.eval (Fin.cases m Fin.elim0) = program (Source.Quote.form (Rows.leastInductive m)) := by
  rw [least,app₁,leastEq,interpretedEq,Inaccessible.Theory.Compile.interpreted,Rows.translateLeast]
theorem matrixValue (m : Nat) (A : Signed.Formula) :
    matrix.eval (two m A.code) =
      program (Source.Quote.form (Inaccessible.Theory.Compile.interpreted (ZF.Omega.translate m A))) := by
  rw [matrix,app₁,ArithmeticTranslation.eval_bodyAt _ eval_valuePair,interpretedEq]
theorem sameValue (i j : Nat) :
    sameP.eval (Fin.cases (Coding.pair i j) Fin.elim0) = program (Source.Quote.form (sameAt i j)) := by
  rw [sameP,app₁,Source.eval_atomP]
  exact symbolEq _

end TimeTravelZF.Arithmetic.Certificate.EmbeddedCode