import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineEmbedTemplate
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
open ZF.Bisimulation
open Inaccessible

open SourceProgram.Checked (run runMove runOk tagEq pairEq taggedAt pairedAt ok tagOk pairOk)
open SourceProgram (literal)
open Translation (leftAt rightAt)

open Indexed (fetch W)
open Target (choose l r raw)
def apply (j : Fin 5) (a b c d : Program 2) :=
  Program.comp (template j).programOf (.cons W (.cons a (.cons b (.cons c (.cons d .nil)))))

def leaf (j : Fin 5) := apply j Target.l Target.r (.zero 2) (.zero 2)
def one (j : Fin 5) := apply j Target.raw (.zero 2) (fetch Target.raw W) (.zero 2)
def both := apply 3 Target.l Target.r (fetch Target.l W) (fetch Target.r W)

def step := choose 0 (leaf 0) (choose 1 (leaf 1)
  (choose 2 (one 2) (choose 3 both (one 4))))
def code (x z : Term n) := Term.binary (Indexed.scan step) x z

def execute (j : Fin 5) {t : Term n} {a b c d : Program 2}
    (l : Proof Δ (.eq (.app a (env step t z)) x))
    (r : Proof Δ (.eq (.app b (env step t z)) y))
    (p₁ : Proof Δ (.eq (.app c (env step t z)) p))
    (q₁ : Proof Δ (.eq (.app d (env step t z)) q)) :
    Proof Δ (.eq (.app (apply j a b c d) (env step t z))
      (.app (template j).programOf (vec5 z x y p q))) := by
  refine Proof.replaceArgs (.equation (.comp _ _ _)) ?_
  exact Fin.cases (depthAt step t z) (Fin.cases l (Fin.cases r
    (Fin.cases p₁ (Fin.cases q₁ (fun i => Fin.elim0 i)))))

def rule0 (z x y : Term n) :
    Proof Δ (.eq (code (cons (.numeral 0) (pair x y)) z)
      (.app (template 0).programOf (vec5 z x y .zero .zero))) := by
  refine (unfoldAt step _ _).eqTrans (branchHit _ 0 ?_)
  exact execute 0 (leftAt step (.numeral 0) x y z) (rightAt step (.numeral 0) x y z)
    (.equation (.zero _)) (.equation (.zero _))

def rule1 (z x y : Term n) :
    Proof Δ (.eq (code (cons (.numeral 1) (pair x y)) z)
      (.app (template 1).programOf (vec5 z x y .zero .zero))) := by
  refine (unfoldAt step _ _).eqTrans (branchSkip (i := 0) (j := 1) (by decide) _ (branchHit _ 1 ?_))
  exact execute 1 (leftAt step (.numeral 1) x y z) (rightAt step (.numeral 1) x y z)
    (.equation (.zero _)) (.equation (.zero _))

def rule2 (z x : Term n) :
    Proof Δ (.eq (code (cons (.numeral 2) x) z)
      (.app (template 2).programOf (vec5 z x .zero (code x z) .zero))) := by
  refine (unfoldAt step _ _).eqTrans (branchSkip (i := 0) (j := 2) (by decide) _ (branchSkip (i := 1) (j := 2) (by decide) _ (branchHit _ 2 ?_)))
  exact execute 2 (MP.right (sourceAt step _ z)) (.equation (.zero _))
    (fromTail step (.numeral 2) x z) (.equation (.zero _))

def rule3 (z x y : Term n) :
    Proof Δ (.eq (code (cons (.numeral 3) (pair x y)) z)
      (.app (template 3).programOf (vec5 z x y (code x z) (code y z)))) := by
  refine (unfoldAt step _ _).eqTrans (branchSkip (i := 0) (j := 3) (by decide) _ (branchSkip (i := 1) (j := 3) (by decide) _ (branchSkip (i := 2) (j := 3) (by decide) _ (branchHit _ 3 ?_))))
  exact execute 3 (leftAt step (.numeral 3) x y z) (rightAt step (.numeral 3) x y z)
    (fromLeft step (.numeral 3) x y z) (fromRight step (.numeral 3) x y z)

def rule4 (z x : Term n) :
    Proof Δ (.eq (code (cons (.numeral 4) x) z)
      (.app (template 4).programOf (vec5 z x .zero (code x z) .zero))) := by
  refine (unfoldAt step _ _).eqTrans (branchSkip (i := 0) (j := 4) (by decide) _ (branchSkip (i := 1) (j := 4) (by decide) _ (branchSkip (i := 2) (j := 4) (by decide) _ (branchSkip (i := 3) (j := 4) (by decide) _ (?_)))))
  exact execute 4 (MP.right (sourceAt step _ z)) (.equation (.zero _))
    (fromTail step (.numeral 4) x z) (.equation (.zero _))
open TreeScan.Travel.Inputs
def claim (z x : Term n) := Formula.imp (context z) (ready z x (code x z))
def test := Test.code (claim (.var (n := 2) 0) (.var 1))

theorem statement (z x : Term n) :
    (claim (.var 0) (.var 1)).subst (slots z x) = claim z x := by
  simp only [claim,Formula.subst,substReady,code,context,envOk,Term.subst_binary,Term.subst_unary,
    Term.subst_one,fst,snd,Term.subst]
  rfl

def read (h : Proof Δ (holds test z x)) : Proof Δ (claim z x) := by
  rw [← statement]
  exact (Test.correct (slots z x) (.imp (.eq _ _) (.eq _ _))).take h

def encode (h : Proof Δ (claim z x)) : Proof Δ (holds test z x) := by
  rw [← statement] at h
  exact (Test.correct (slots z x) (.imp (.eq _ _) (.eq _ _))).give h

def use (h : Proof Δ (holds test z x)) :
    Proof (context z :: Δ) (ready z x (code x z)) :=
  (PRA.under _ (read h)).impElim (.logical (.premise .zero))

def change (e : Proof Δ (.eq (code x z) p)) (h : Proof Δ (ready z x p)) :
    Proof Δ (ready z x (code x z)) := (mapOne (course Base.proofStep) e).eqTrans h

def closed : Closed test where
  eq z x y := encode (.impIntro (change (rule0 z x y)
    (run (x := x) (y := y) 0 (.conjIntro (.logical (.premise .zero)) (.logical (.premise .zero))))))
  mem z x y := encode (.impIntro (change (rule1 z x y)
    (run (x := x) (y := y) 1 (.conjIntro (.logical (.premise .zero)) (.logical (.premise .zero))))))
  neg := by
    intro n Δ z x h
    exact encode (.impIntro (change (rule2 z x)
      (run (x := x) (y := .zero) 2 (.conjIntro (.logical (.premise .zero)) (use h)))))
  conj := by
    intro n Δ z x y h t
    exact encode (.impIntro (change (rule3 z x y)
      (run (x := x) (y := y) 3 (.conjIntro (.logical (.premise .zero)) (.conjIntro (use h) (use t))))))
  ex := by
    intro n Δ z x h
    exact encode (.impIntro (change (rule4 z x)
      (run (x := x) (y := .zero) 4 (.conjIntro (.logical (.premise .zero)) (use h)))))

def quoted (ctx : Proof Δ (envOk w g)) (h : Proof Δ (holds test (pair w g) x)) :
    Link Δ w g (SourceProgram.Checked.run (shape x)) (target (embedded x)) := by
  have l := pairFields.left (Γ := Δ) w g
  have r := pairFields.right (Γ := Δ) w g
  have u := (read h).impElim ((mapTwo Context.valid r l).eqTrans ctx)
  exact ⟨runOk _ (shapeOk _),numeralOk _ _,_,
    u.eqTrans (mapTwo .nodeCode l (mapTwo .nodeCode r (.refl _)))⟩



end Embed
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Quote
