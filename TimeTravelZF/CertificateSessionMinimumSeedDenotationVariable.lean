import TimeTravelZF.CertificateSessionMinimumSeedDenotationTerm

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.SeedDenotation
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Assembly
open Indexed (X W fetch scan)
open Translation (split leftAt rightAt fromLeft fromRight fromTail fromDeeper)
open DenialCode (termP atomP formP)
variable {n : Nat} {Δ : List (Formula n)}
variable {w v z x y a b d m i : Term n}
set_option maxHeartbeats 1000000

open Inaccessible.Induction
open DenialCode (termStep)
open SourceProgram.Checked (taggedAt)

def boundVar (x : Term n) := appCode (.numeral 2)
  (taggedAt 0 (.unary SourceProgram.literal x))
  (cons (.numeral Base.Equations.literal) (cons (.numeral Base.Equations.literal) .zero))

def freeVar (x d : Term n) := appCode .one (.numeral (program Transfer.Literal.program))
  (cons (cons .zero (.unary .succ (.binary .sub x d))) .zero)

def localEq (x d : Term n) (lt : Proof Δ (.eq (.binary .sub d x) (.unary .succ a))) :
    Proof Δ (.eq (arithmetic (cons .zero x) d) (boundVar x)) := by
  let z := cons .zero x
  let xs := env termStep z d
  have i := MP.right (sourceAt (Δ := Δ) termStep z d)
  have g := binaryComp .sub W Target.raw xs (depthAt termStep z d) i
  refine (unfoldAt termStep z d).eqTrans (branchHit _ 0 (takeSucc _ _ _ xs (g.eqTrans lt) ?_))
  exact wrapAt 1 (wrapAt 2 (pairAt
    (SourceProgram.Checked.tagEq 0 (unaryComp SourceProgram.literal _ _ i))
    (pairAt (constantAt _ _) (pairAt (constantAt _ _) (constantAt 0 _)))))

def unaryAt {p : Program 2} (j : Nat)
    (h : Proof Δ (.eq (.app p (slots a b)) x)) :
    Proof Δ (.eq (.app (Target.unary j p) (slots a b))
      (appCode .one (.numeral j) (cons x .zero))) :=
  wrapAt 1 (wrapAt 1 (wrapAt j (pairAt h (constantAt 0 _))))

def freeEq (x d : Term n) (ge : Proof Δ (.eq (.binary .sub d x) .zero)) :
    Proof Δ (.eq (arithmetic (cons .zero x) d) (freeVar x d)) := by
  let z := cons .zero x
  let xs := env termStep z d
  have i := MP.right (sourceAt (Δ := Δ) termStep z d)
  have l := depthAt (Δ := Δ) termStep z d
  have g := binaryComp .sub W Target.raw xs l i
  refine (unfoldAt termStep z d).eqTrans (branchHit _ 0 (takeZero _ _ _ xs (g.eqTrans ge) ?_))
  have diff := binaryComp .sub Target.raw W xs i l
  have succ := unaryComp .succ _ xs diff
  have t := wrapAt 0 succ
  exact unaryAt (program Transfer.Literal.program) t

def boundOk (w x : Term n) : Proof Δ (expression w (boundVar x)) :=
  applicationOk (SourceProgram.Checked.tagOk 0 (SourceProgram.Checked.literalOk x))
    (consArgs (literalOk _) (consArgs (literalOk _) (nilArgs _)))

def freeOk (h : Proof Δ (lower m (.unary .succ (.binary .sub x d)))) :
    Proof Δ (expression (.unary .succ m) (freeVar x d)) :=
  appOne Transfer.Literal.program (variableOk (TreeScan.incBound h))

end TimeTravelZF.Arithmetic.Certificate.SeedDenotation
