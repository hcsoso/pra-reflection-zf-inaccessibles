import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineImage
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Quote
open Program Stopping PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open ClaimCode.Path.ArithmeticRead (direct directValid)
open Template (Row pairMove)
open SourceProgram.Checked.AllowanceRead (target)
open AnswerCode.Route.Service (numeralStep)
set_option maxRecDepth 9000
set_option maxHeartbeats 300000
set_option pp.maxSteps 85
variable {n m r : Nat} {Δ : List (Formula n)} {w g x y z : Term n}
open TreeScan.Travel (pair fst snd)
open TreeScan.Travel.Agreement hiding project
open Scan.MP
open Translation (split leftAt rightAt fromLeft fromRight fromTail)
open TreeScan.Travel.Agreement.ProofTree.Depth.Ledger
variable {p q a b : Term n}
open TreeScan.Travel.Inputs (Test.code Test.correct)
open BodyInduction (Closed holds)

namespace Embed
open TreeScan
open ZF.Bisimulation
open Inaccessible

open SourceProgram.Checked (run runMove runOk tagEq pairEq taggedAt pairedAt ok tagOk pairOk)
open SourceProgram (literal)
open Translation (leftAt rightAt)

def shape (x : Term n) := Term.binary EmbeddedCode.shape x .zero
def embedded (x : Term n) := Term.unary TriggerKeys.embedCode x

def shapeOk (x : Term n) : Proof Δ (ok (shape x)) :=
  CodeValidity.total CodeValidity.embedZero CodeValidity.embedRule x .zero

def atoms (x y : Term n) := pairedAt (.unary literal x) (.unary literal y)
def children (x y : Term n) := pairedAt (shape x) (shape y)
def branch0 (x y : Term n) :
    Proof Δ (.eq (shape (cons (.numeral 0) (pair x y))) (taggedAt 0 (atoms x y))) := by
  let s := EmbeddedCode.step
  refine (unfoldAt s _ _).eqTrans (branchHit _ 0 ?_)
  exact tagEq 0 (pairEq (unaryComp literal _ _ (leftAt s (.numeral 0) x y .zero))
    (unaryComp literal _ _ (rightAt s (.numeral 0) x y .zero)))

def branch1 (x y : Term n) :
    Proof Δ (.eq (shape (cons (.numeral 1) (pair x y))) (taggedAt 1 (atoms x y))) := by
  let s := EmbeddedCode.step
  refine (unfoldAt s _ _).eqTrans (branchSkip (i := 0) (j := 1) (by decide) _ (branchHit _ 1 ?_))
  exact tagEq 1 (pairEq (unaryComp literal _ _ (leftAt s (.numeral 1) x y .zero))
    (unaryComp literal _ _ (rightAt s (.numeral 1) x y .zero)))

def branch2 (x : Term n) :
    Proof Δ (.eq (shape (cons (.numeral 2) x)) (taggedAt 8 (shape x))) := by
  let s := EmbeddedCode.step
  refine (unfoldAt s _ _).eqTrans (branchSkip (i := 0) (j := 2) (by decide) _ (branchSkip (i := 1) (j := 2) (by decide) _ (branchHit _ 2 ?_)))
  exact tagEq 8 (fromTail s (.numeral 2) x .zero)

def branch3 (x y : Term n) :
    Proof Δ (.eq (shape (cons (.numeral 3) (pair x y))) (taggedAt 9 (children x y))) := by
  let s := EmbeddedCode.step
  refine (unfoldAt s _ _).eqTrans (branchSkip (i := 0) (j := 3) (by decide) _ (branchSkip (i := 1) (j := 3) (by decide) _ (branchSkip (i := 2) (j := 3) (by decide) _ (branchHit _ 3 ?_))))
  exact tagEq 9 (pairEq (fromLeft s (.numeral 3) x y .zero) (fromRight s (.numeral 3) x y .zero))

def branch4 (x : Term n) :
    Proof Δ (.eq (shape (cons (.numeral 4) x)) (taggedAt 10 (shape x))) := by
  let s := EmbeddedCode.step
  refine (unfoldAt s _ _).eqTrans (branchSkip (i := 0) (j := 4) (by decide) _ (branchSkip (i := 1) (j := 4) (by decide) _ (branchSkip (i := 2) (j := 4) (by decide) _ (branchSkip (i := 3) (j := 4) (by decide) _ (?_)))))
  exact tagEq 10 (fromTail s (.numeral 4) x .zero)

structure Value (Δ : List (Formula n)) (w g a x : Term n) where
  valid : Proof Δ (ok a)
  link : Link Δ w g (run a) (target x)

variable (ctx : Proof Δ (envOk w g))

def literalAt (x : Term n) : Value Δ w g (.unary literal x) x :=
  ⟨SourceProgram.Checked.literalOk _,SourceProgram.Checked.Literal.sourceOk _ _,numeralOk _ _,
    SourceProgram.Checked.Literal.correctRow ctx x⟩

def binaryAt (f : Program 2) (l : Value Δ w g a x) (r : Value Δ w g b y) :
    Value Δ w g (SourceProgram.Checked.code (program f) a b) (.binary f x y) := by
  have valid := JournalCode.twoOk (fixedSymbol f) l.valid r.valid
  have a₀ := binary ctx f l.link r.link rfl rfl
  let h := SourceProgram.Checked.composeRow ctx f l.valid r.valid
  exact ⟨valid,chain ctx ⟨runOk _ valid,a₀.left,h⟩ a₀⟩

def pairAt (l : Value Δ w g a x) (r : Value Δ w g b y) :
    Value Δ w g (pairedAt a b) (pair x y) :=
  binaryAt ctx .pairCode l r

def tagAt (j : Nat) (l : Value Δ w g a x) :
    Value Δ w g (taggedAt j a) (cons (.numeral j) x) := by
  have e := Ground.unary (Δ := Δ) literal j
  rw [SourceProgram.literalEq] at e
  have f := literalAt ctx (.numeral j)
  have z : Value Δ w g (.numeral (program (Source.Quote.lit j))) (.numeral j) :=
    ⟨fixedSymbol _,cast f.link (runMove e) (.refl _)⟩
  exact binaryAt ctx .nodeCode z l

end Embed
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Quote
