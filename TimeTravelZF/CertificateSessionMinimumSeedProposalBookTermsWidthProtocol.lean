import TimeTravelZF.CertificateSessionMinimumSeedProposalBookTermsWidth
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer.Descent.Terms
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal TreeScan
open TreeScan.Travel (fst snd pair plus)
open TreeScan.Travel.Agreement hiding project
open TreeScan.Travel.Inputs
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TupleCode (first rest)
open Uniform.Fields.SeedScanner.Sequence (headEq restEq)
open Script.Scan (nonzeroTerm liveEq needLive)
open Descend (arg deny)
open Traversal (choose)
open BodyInduction (twice minusTwo)
open ArityProgram (termArity)
variable {n m : Nat} {Δ : List (Formula n)}
variable {x y z a b c d e i f k s l t h j w u v g r B : Term n} {P : Program 2}
set_option maxRecDepth 7500
set_option maxHeartbeats 650000
set_option pp.maxSteps 140
attribute [local irreducible] Arithmetic.Certificate.program

open Uniform.Fields.SeedScanner
open BodyInduction (entry termStep)
open BodyInduction.Scope (next3)
open Descent.Width (wide fits)
open NumberLift (fixed)
namespace Check

variable {M : Machine}
theorem resultSub (z s v : Term n) (σ : Fin n → Term m) :
    (result z s v).subst σ = result (z.subst σ) (s.subst σ) (v.subst σ) := by
  simp only [result,Width.wide,WidthScan.valid,WidthScan.run,WidthScan.key,WidthScan.reserve,
    pair,plus,level,depth,next3,width,budget,rem,TupleCode.first,rest,Evaluation.lower,Evaluation.raw,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero]

def template := result (.var (n := 3) 0) (.var 1) (.var 2)
def test (M : Machine) : Driver :=
  {driver (.zero 2) M with result := Test.code template}

def give (M : Machine) (h : Proof Δ (result z s v)) : Proof Δ ((test M).valid z s v) := by
  apply (Test.correct (Scan.inputs z s v) (A := template) (.eq _ _)).give
  rw [template,resultSub]
  exact h

def take (h : Proof Δ ((test M).valid z s v)) : Proof Δ (result z s v) := by
  have e := (Test.correct (Scan.inputs z s v) (A := template) (.eq _ _)).take h
  rw [template,resultSub] at e
  exact e

structure Cases (M : Machine) where
  variableCase {n : Nat} {Δ : List (Formula n)} {s : Term n} (z : Term n) :
    Proof Δ (data s) → Proof Δ (tag s 0) →
    Proof Δ (result z s (M.varStep.subst (Scan.inputs s .zero .zero)))
  zeroCase {n : Nat} {Δ : List (Formula n)} {s : Term n} (z : Term n) :
    Proof Δ (data s) → Proof Δ (tag s 1) →
    Proof Δ (result z s (M.zeroStep.subst (Scan.inputs s .zero .zero)))
  succ {n : Nat} {Δ : List (Formula n)} {s z v : Term n} :
    Proof Δ (data s) → Proof Δ (tag s 2) → Proof Δ (result z (next s) v) →
    Proof Δ (result z s (M.succStep.subst (Scan.inputs s v .zero)))
  binary {n j : Nat} {Δ : List (Formula n)} {s z v w : Term n} :
    3 ≤ j → j < 5 → Proof Δ (data s) → Proof Δ (tag s j) →
    Proof Δ (result z (left s) v) → Proof Δ (result z (right s) w) →
    Proof Δ (result z s (M.binaryStep.subst (Scan.inputs s v w)))

def protocol (N : Next) (C : Cases M) : (test M).Protocol where
  positive := Driver.positive _
  leaf := by
    intro n Δ z s h e
    refine branch (recover (P := .zero 2) (M := M) h) ?_
    intro j bound t
    have q := (deg (.zero 2) M t).symmEq.eqTrans (PRA.under _ e)
    have m := merge (.zero 2) M t .zero .zero
    have ok := PRA.under (tag s j) (recover (P := .zero 2) (M := M) h)
    match j with
    | 0 => exact Driver.validMap (D := test M) (.refl _) m (give M (C.variableCase z ok t))
    | 1 => exact Driver.validMap (D := test M) (.refl _) m (give M (C.zeroCase z ok t))
    | 2 | _+3 => exact .absurd (.impElim (.succNotZero _) q)
  enter := enter (P := .zero 2) (M := M) N
  unary := by
    intro n Δ z s v h e g y
    refine branch (recover (P := .zero 2) (M := M) h) ?_
    intro j bound t
    have q := deg (.zero 2) M t
    have l := leftChild (.zero 2) M t
    have m := merge (.zero 2) M t v .zero
    have ok := PRA.under (tag s j) (recover (P := .zero 2) (M := M) h)
    have a := take (M := M) (Driver.validMap (D := test M) l.symmEq (.refl _) (PRA.under _ y))
    match j with
    | 0 | 1 => exact .absurd ((PRA.under _ e).impElim q)
    | 2 => exact Driver.validMap (D := test M) (.refl _) m (give M (C.succ ok t a))
    | _+3 =>
      have f := ((mapOne .pred q).eqTrans (predSucc _)).symmEq.eqTrans (PRA.under _ g)
      exact .absurd (.impElim (.succNotZero _) f)
  other := by
    intro n Δ z s h e g
    refine branch (recover (P := .zero 2) (M := M) h) ?_
    intro j bound t
    have q := deg (.zero 2) M t
    match j with
    | 0 | 1 => exact .absurd ((PRA.under _ e).impElim q)
    | 2 => exact .absurd ((PRA.under _ g).impElim ((mapOne .pred q).eqTrans (predSucc _)))
    | _+3 =>
      exact Driver.activeMap (D := test M) (rightChild (.zero 2) M s)
        (allow M (.zero 2) _ (N.binary (by omega) bound (PRA.under _ (recover (P := .zero 2) (M := M) h)) t).conjRight)
  binary := by
    intro n Δ z s v w h e g x y
    refine branch (recover (P := .zero 2) (M := M) h) ?_
    intro j bound t
    have q := deg (.zero 2) M t
    match j with
    | 0 | 1 => exact .absurd ((PRA.under _ e).impElim q)
    | 2 => exact .absurd ((PRA.under _ g).impElim ((mapOne .pred q).eqTrans (predSucc _)))
    | i+3 =>
      have a := take (M := M) (Driver.validMap (D := test M) (leftChild (.zero 2) M t).symmEq (.refl _) (PRA.under _ x))
      have b := take (M := M) (Driver.validMap (D := test M) (rightChild (Δ := tag s (i+3) :: Δ) (.zero 2) M s).symmEq (.refl _) (PRA.under _ y))
      exact Driver.validMap (D := test M) (.refl _) (merge (.zero 2) M t v w)
        (give M (C.binary (by omega) bound (PRA.under _ (recover (P := .zero 2) (M := M) h)) t a b))


def execute (C : Cases M) (z f : Term n)
    (ht : Proof Δ (Bounds.inTerm k t)) (hj : Proof Δ (Internal.lower .one j))
    (can : Proof Δ (NumberLift.canonical g)) (rows : Proof Δ (args k (.numeral 2) g)) :
    Proof Δ (wide (two (Width.sizeAt k z)) (run M t f k j g)) := by
  have a := allow M (.zero 2) z (seedData f ht hj can rows)
  have q := Driver.execute (protocol (nextData raised) C) a
  have e := headRank (Δ := Δ) t f k (BodyInduction.twice t) (BodyInduction.twice t) j g
  have r := take (M := M) (Driver.validMap (D := test M) (.refl _)
    (mapTwo M.rules.execute e.symmEq (.refl _)) q)
  exact WidthScan.change (.refl _) (baseSize _ _ _) (unpack z r)

end Check

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer.Descent.Terms
