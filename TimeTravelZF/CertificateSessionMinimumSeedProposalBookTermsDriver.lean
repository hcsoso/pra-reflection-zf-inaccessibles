import TimeTravelZF.CertificateSessionMinimumSeedProposalBookTermsRoute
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

variable {M : Machine}
structure Next where
  succ {n : Nat} {Δ : List (Formula n)} {s : Term n} :
    Proof Δ (data s) → Proof Δ (tag s 2) → Proof Δ (data (next s))
  binary {n j : Nat} {Δ : List (Formula n)} {s : Term n} :
    3 ≤ j → j < 5 → Proof Δ (data s) → Proof Δ (tag s j) →
    Proof Δ (.conj (data (left s)) (data (right s)))

structure Cases (P : Program 2) (M : Machine) where
  variableCase {n : Nat} {Δ : List (Formula n)} {s : Term n} (z : Term n) :
    Proof Δ (data s) → Proof Δ (tag s 0) →
    Proof Δ (valid P z s (M.varStep.subst (Scan.inputs s .zero .zero)))
  zeroCase {n : Nat} {Δ : List (Formula n)} {s : Term n} (z : Term n) :
    Proof Δ (data s) → Proof Δ (tag s 1) →
    Proof Δ (valid P z s (M.zeroStep.subst (Scan.inputs s .zero .zero)))
  succ {n : Nat} {Δ : List (Formula n)} {s z v : Term n} :
    Proof Δ (data s) → Proof Δ (tag s 2) → Proof Δ (valid P z (next s) v) →
    Proof Δ (valid P z s (M.succStep.subst (Scan.inputs s v .zero)))
  binary {n j : Nat} {Δ : List (Formula n)} {s z v w : Term n} :
    3 ≤ j → j < 5 → Proof Δ (data s) → Proof Δ (tag s j) →
    Proof Δ (valid P z (left s) v) → Proof Δ (valid P z (right s) w) →
    Proof Δ (valid P z s (M.binaryStep.subst (Scan.inputs s v w)))

def headRank (t f k B r j g : Term n) :
    Proof Δ (.eq (TupleCode.first (frame t f k B r j g)) t) :=
  headEq (.refl _)

def enter (N : Next) (h : Proof Δ ((driver P M).active z s))
    (e : Proof Δ (nonzeroTerm ((driver P M).degree s))) :
    let D := driver P M
    Proof Δ (.conj (D.active z (D.left s))
      (Internal.lower (D.pay s) (.unary .succ (.binary .add (D.pay (D.left s)) (D.fee s .zero))))) := by
  let D := driver P M
  refine branch (recover h) ?_
  intro j bound t
  have l := leftChild P M t
  have q := mapOne .pred (deg P M t)
  have ok := PRA.under (tag s j) (recover h)
  match j with
  | 0 | 1 => exact .absurd ((PRA.under _ e).impElim (deg P M t))
  | 2 =>
    have r := (mapOne tailP l).eqTrans (headRank _ _ _ _ _ _ _)
    exact .conjIntro (Driver.activeMap l (allow _ _ _ (N.succ ok t)))
      (Driver.costUnary D (replaceBound (.refl _) (mapOne .succ r.symmEq) (tailLt ok))
        (q.eqTrans (predSucc _)))
  | i+3 =>
    have a := (mapOne tailP l).eqTrans (headRank _ _ _ _ _ _ _)
    have b := (mapOne tailP (rightChild (Δ := tag s (i+3) :: Δ) P M s)).eqTrans (headRank _ _ _ _ _ _ _)
    exact .conjIntro (Driver.activeMap l (allow _ _ _ (N.binary (by omega) bound ok t).conjLeft))
      (Driver.costBinary D (replaceBound (.refl _) (mapOne .succ a.symmEq) (lhsLt ok t))
        (replaceBound (.refl _) (mapOne .succ b.symmEq) (rhsLt ok t))
        (liveEq (q.eqTrans (predSucc _)).symmEq (.succNotZero _)))

def protocol (N : Next) (C : Cases P M) : (driver P M).Protocol where
  positive := Driver.positive _
  leaf := by
    intro n Δ z s h e
    refine branch (recover h) ?_
    intro j bound t
    have q := (deg P M t).symmEq.eqTrans (PRA.under _ e)
    have m := merge P M t .zero .zero
    have ok := PRA.under (tag s j) (recover h)
    match j with
    | 0 => exact Driver.validMap (.refl _) m (give M (C.variableCase z ok t))
    | 1 => exact Driver.validMap (.refl _) m (give M (C.zeroCase z ok t))
    | 2 | _+3 => exact .absurd (.impElim (.succNotZero _) q)
  enter := enter N
  unary := by
    intro n Δ z s v h e g y
    refine branch (recover h) ?_
    intro j bound t
    have q := deg P M t
    have l := leftChild P M t
    have m := merge P M t v .zero
    have ok := PRA.under (tag s j) (recover h)
    have a := take (Driver.validMap l.symmEq (.refl _) (PRA.under _ y))
    match j with
    | 0 | 1 => exact .absurd ((PRA.under _ e).impElim q)
    | 2 => exact Driver.validMap (.refl _) m (give M (C.succ ok t a))
    | _+3 =>
      have f := ((mapOne .pred q).eqTrans (predSucc _)).symmEq.eqTrans (PRA.under _ g)
      exact .absurd (.impElim (.succNotZero _) f)
  other := by
    intro n Δ z s h e g
    refine branch (recover h) ?_
    intro j bound t
    have q := deg P M t
    match j with
    | 0 | 1 => exact .absurd ((PRA.under _ e).impElim q)
    | 2 => exact .absurd ((PRA.under _ g).impElim ((mapOne .pred q).eqTrans (predSucc _)))
    | _+3 =>
      exact Driver.activeMap (rightChild P M s)
        (allow _ _ _ (N.binary (by omega) bound (PRA.under _ (recover h)) t).conjRight)
  binary := by
    intro n Δ z s v w h e g x y
    refine branch (recover h) ?_
    intro j bound t
    have q := deg P M t
    match j with
    | 0 | 1 => exact .absurd ((PRA.under _ e).impElim q)
    | 2 => exact .absurd ((PRA.under _ g).impElim ((mapOne .pred q).eqTrans (predSucc _)))
    | i+3 =>
      have a := take (Driver.validMap (leftChild P M t).symmEq (.refl _) (PRA.under _ x))
      have b := take (Driver.validMap (rightChild (Δ := tag s (i+3) :: Δ) P M s).symmEq (.refl _) (PRA.under _ y))
      exact Driver.validMap (.refl _) (merge P M t v w)
        (give M (C.binary (by omega) bound (PRA.under _ (recover h)) t a b))

def run (M : Machine) (t f k j g : Term n) :=
  Term.binary M.rules.execute t (seed t f k j g)

def execute (N : Next) (C : Cases P M) (z : Term n) (h : Proof Δ (data (seed t f k j g))) :
    Proof Δ (valid P z (seed t f k j g) (run M t f k j g)) := by
  have q := Driver.execute (protocol N C) (allow M P z h)
  have e := headRank (Δ := Δ) t f k (BodyInduction.twice t) (BodyInduction.twice t) j g
  exact take (Driver.validMap (.refl _) (mapTwo M.rules.execute e.symmEq (.refl _)) q)

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer.Descent.Terms
