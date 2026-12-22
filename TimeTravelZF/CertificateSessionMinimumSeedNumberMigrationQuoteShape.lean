import TimeTravelZF.CertificateSessionMinimumSeedNumberMigrationQuoteCompile
import TimeTravelZF.CertificateSessionMinimumSeedDenotationSum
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
open SeedDenotation (tagEq pairEq)
open Translation (split leftAt rightAt fromLeft fromRight fromTail)
open Matrix (shape)
open TreeScan.Travel.Agreement.ProofTree.Depth.Ledger
variable {p q a b : Term n}

def binary (ctx : Proof Δ (envOk w g)) (f : Program 2)
    (l : Link Δ w g a x) (r : Link Δ w g b y)
    (ex : x = target p) (ey : y = target q) :
    Link Δ w g (Translation.bin (program f) a b) (target (.binary f p q)) := by
  subst x y
  have e : ∀ i, Link Δ w g (slots a b i) (nums (slots p q) i) :=
    Fin.cases l (Fin.cases r (fun i => Fin.elim0 i))
  exact chain ctx (replaceAll ctx f e) (compile f ctx (slots p q))

def tag (ctx : Proof Δ (envOk w g)) (j : Nat)
    (l : Link Δ w g a (target x)) :
    Link Δ w g (SeedDenotation.tag j a) (target (cons (.numeral j) x)) := by
  have e := Ground.unary (Δ := Δ) Target.numerals j
  have u : Link Δ w g (.numeral (Target.N j)) (target (.numeral j)) :=
    cast (same ctx (numeralOk _ _)) e (.refl _)
  exact binary ctx .nodeCode u l rfl rfl

def join (ctx : Proof Δ (envOk w g)) (l : Link Δ w g a (target x))
    (r : Link Δ w g b (target y)) :
    Link Δ w g (SeedDenotation.pair a b) (target (pair x y)) :=
  binary ctx .pairCode l r rfl rfl

namespace Shape
def atoms (x y : Term n) := SeedDenotation.pair (target x) (target y)
def children (x y : Term n) := SeedDenotation.pair (shape x) (shape y)
def branch0 (x y : Term n) :
    Proof Δ (.eq (shape (cons (.numeral 0) (pair x y))) (SeedDenotation.tag 0 (atoms x y))) := by
  let s := MatrixCode.step
  refine (unfoldAt s _ _).eqTrans (branchHit _ 0 ?_)
  exact tagEq 0 (pairEq (unaryComp Target.numerals _ _ (leftAt s (.numeral 0) x y .zero))
    (unaryComp Target.numerals _ _ (rightAt s (.numeral 0) x y .zero)))

def branch1 (x y : Term n) :
    Proof Δ (.eq (shape (cons (.numeral 1) (pair x y))) (SeedDenotation.tag 1 (atoms x y))) := by
  let s := MatrixCode.step
  refine (unfoldAt s _ _).eqTrans (branchSkip (i := 0) (j := 1) (by decide) _ (branchHit _ 1 ?_))
  exact tagEq 1 (pairEq (unaryComp Target.numerals _ _ (leftAt s (.numeral 1) x y .zero))
    (unaryComp Target.numerals _ _ (rightAt s (.numeral 1) x y .zero)))

def branch2 (x : Term n) :
    Proof Δ (.eq (shape (cons (.numeral 2) x)) (SeedDenotation.tag 2 (shape x))) := by
  let s := MatrixCode.step
  refine (unfoldAt s _ _).eqTrans (branchSkip (i := 0) (j := 2) (by decide) _ (branchSkip (i := 1) (j := 2) (by decide) _ (branchHit _ 2 ?_)))
  exact tagEq 2 (fromTail s (.numeral 2) x .zero)

def branch3 (x y : Term n) :
    Proof Δ (.eq (shape (cons (.numeral 3) (pair x y))) (SeedDenotation.tag 3 (children x y))) := by
  let s := MatrixCode.step
  refine (unfoldAt s _ _).eqTrans (branchSkip (i := 0) (j := 3) (by decide) _ (branchSkip (i := 1) (j := 3) (by decide) _ (branchSkip (i := 2) (j := 3) (by decide) _ (branchHit _ 3 ?_))))
  exact tagEq 3 (pairEq (fromLeft s (.numeral 3) x y .zero) (fromRight s (.numeral 3) x y .zero))

def branch4 (x : Term n) :
    Proof Δ (.eq (shape (cons (.numeral 4) x)) (SeedDenotation.tag 4 (shape x))) := by
  let s := MatrixCode.step
  refine (unfoldAt s _ _).eqTrans (branchSkip (i := 0) (j := 4) (by decide) _ (branchSkip (i := 1) (j := 4) (by decide) _ (branchSkip (i := 2) (j := 4) (by decide) _ (branchSkip (i := 3) (j := 4) (by decide) _ (?_)))))
  exact tagEq 4 (fromTail s (.numeral 4) x .zero)
end Shape
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Quote