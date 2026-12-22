import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineEmbedded
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
open Program Stopping PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded
open ClaimCode.Path.ArithmeticRead (direct directValid)
open TreeScan.Travel.Agreement
open Script.Scan (nonzeroTerm liveEq)
open Template (Row pairMove)
open Transfer Aux Aux.Replay
open Safe
open ScannerCode (fixedP)
open RootCut (four)
set_option maxRecDepth 9000
set_option maxHeartbeats 90000
set_option pp.maxSteps 120
namespace CodeValidity
open Indexed (X W fetch scan)
open SourceProgram (tagged paired literal)
open SourceProgram.Checked (ok tagOk pairOk literalOk)
open Translation (lhsLt rhsLt fromLeft fromRight fromTail)
open Scan.MP (lhs)
variable {n : Nat} {Δ : List (Formula n)} {x y a b i d : Term n}
variable {p q s : Program 2}

def iterate (s : Program 2) :=
  Program.recNat (.proj 0 : Program 1) (s.apply₂ (.proj 0) (.proj 1))

def Preserves (s : Program 2) :=
  ∀ {m : Nat} {Γ : List (Formula m)} (j l : Term m), Proof Γ (ok l) → Proof Γ (ok (.binary s j l))

def loopNext (h : Preserves s) (i a : Term n) (r : Proof Δ (ok (.binary (iterate s) i a))) :
    Proof Δ (ok (.binary (iterate s) (.unary .succ i) a)) := by
  let σ := Scan.inputs i (.binary (iterate s) i a) a
  have e := (recStep (Δ := Δ) i a (.proj 0) (s.apply₂ (.proj 0) (.proj 1))).eqTrans
    (binaryComp s _ _ σ (.equation (.proj 0 σ)) (.equation (.proj 1 σ)))
  exact SeedSymbols.move e (h i _ r)

def loop (h : Preserves s) (i a : Term n) (init : Proof Δ (ok a)) :
    Proof Δ (ok (.binary (iterate s) i a)) := by
  let A := Formula.imp (ok (rise a)) (ok (.binary (iterate s) (.var 0) (rise a)))
  have q : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.eq _ _)) ?_ ?_
    · simp only [A,ok,symbolOk,Formula.instantiate,Formula.subst,Term.subst_binary,Term.subst_one,
        Inaccessible.Deduction.Permanent.Merge.Reserve.History.numberSubst,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (SeedSymbols.move ((recBase a (.proj 0) _).eqTrans
        (.equation (.proj 0 _))) (.logical (.premise .zero)))
    · simp only [A,ok,symbolOk,atSuccessor,Formula.subst,Term.subst_binary,Term.subst_one,
        Inaccessible.Deduction.Permanent.Merge.Reserve.History.numberSubst,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (.impIntro (loopNext h (.var 0) (rise a)
        (.impElim (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))
  have v := Proof.allElim i q
  simp only [A,ok,symbolOk,Formula.instantiate,Formula.subst,Term.subst_binary,Term.subst_one,
    Inaccessible.Deduction.Permanent.Merge.Reserve.History.numberSubst,dropRise,Term.subst,Fin.cases_zero] at v
  exact v.impElim init

def closeRule (j : Nat) : Preserves (tagged j (.proj 1)) := by
  intro m Γ i l h
  exact liftTag j (SeedSymbols.move (.equation (.proj 1 (Scan.slots i l))) h)

def rep (a b : Term n) : Proof Δ (ok (.binary BookCode.rep a b)) := by
  have v : Proof Δ (ok (.binary BookCode.variableP a b)) := liftTag 0 (lit _ _ _)
  have z : Proof Δ (ok (.binary (Target.c (program (Source.Quote.lit 0))) a b)) :=
    SeedSymbols.move (constantAt _ _) (fixedSymbol (Source.Quote.lit 0))
  have e : Proof Δ (ok (.binary BookCode.same a b)) :=
    SeedSymbols.move (unaryComp EmbeddedCode.sameP _ (Scan.slots a b) (.refl _)) (same _)
  exact liftTag 10 (liftTag 9 (liftPair (liftTag 5 (liftPair v z)) e))

def linkRule : Preserves BookCode.link := by
  intro m Γ i l h
  exact liftTag 9 (liftPair (rep i l) (SeedSymbols.move (.equation (.proj 1 (Scan.slots i l))) h))

def payload (a b : Term n) : Proof Δ (ok (.binary BookCode.payload a b)) := by
  have l : Proof Δ (ok (.binary (EmbeddedCode.least.apply₁ (.proj 0)) a b)) :=
    SeedSymbols.move (unaryComp EmbeddedCode.least _ (Scan.slots a b) (.equation (.proj 0 _))) (least _)
  have z : Proof Δ (ok (.binary (SourceProgram.generator.apply₁ (.proj 1)) a b)) :=
    SeedSymbols.move (unaryComp SourceProgram.generator _ (Scan.slots a b) (.equation (.proj 1 _)))
      (SourceProgram.checkedOk SourceProgram.raw _)
  exact liftTag 9 (liftPair l (liftTag 9 (liftPair (matrix a b) (liftTag 8 z))))

def body (a b : Term n) : Proof Δ (ok (.binary BookCode.body a b)) :=
  SeedSymbols.move (binaryComp BookCode.rows _ _ (Scan.slots a b) (.equation (.proj 0 _)) (.refl _))
    (loop linkRule a _ (payload a b))

def base (a b : Term n) : Proof Δ (ok (.binary BookCode.base a b)) :=
  SeedSymbols.move (binaryComp (BookCode.enclose 10) _ _ (Scan.slots a b) (.refl _) (.refl _))
    (loop (closeRule 10) _ _ (body a b))

def badOk (a b : Term n) : Proof Δ (ok (.binary BookCode.bad a b)) :=
  SeedSymbols.move (binaryComp (BookCode.enclose 11) _ _ (Scan.slots a b) (.equation (.proj 0 _)) (.refl _))
    (loop (closeRule 11) a _ (base a b))

def book (w : Term 2) {Γ : List (Formula 2)} : Proof Γ (expression w BookCode.book) :=
  SourceProgram.Checked.runOk w (badOk _ _)

def leastOk (w : Term 2) {Γ : List (Formula 2)} : Proof Γ (expression w GroupCode.least) :=
  SourceProgram.Checked.runOk w (least _)

def matrixOk (w : Term 2) {Γ : List (Formula 2)} : Proof Γ (expression w GroupCode.matrix) :=
  SourceProgram.Checked.runOk w (matrix _ _)

end CodeValidity
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
