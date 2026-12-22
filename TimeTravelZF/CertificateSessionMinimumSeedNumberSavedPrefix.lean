import TimeTravelZF.CertificateSessionMinimumSeedProposalStockVisit
import TimeTravelZF.CertificateSessionMinimumSeedNumberAgreePaired
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.NumberSaved.Prefix
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan
open TreeScan.Travel.Agreement hiding project
open Uniform.Fields.SeedScanner
open ClaimCode.Path.ArithmeticRead (direct directValid)
open ClaimCode.Path (fromEnv)
open Template (Row HistoryRow)
open Template.Standard (Admissible)
open Pattern (Slots)
open MinimumFold.Pack (Expressible)
open MinimumFold.Pack.ContextCode
open Uniform (hypotheses)
variable {n m d : Nat} {Δ : List (Formula n)} {Γ : List (Formula 2)}
variable {w g a b c x y z : Term 2} {L : HistoryInduction.Language}
set_option maxHeartbeats 450000
set_option maxRecDepth 7500
set_option pp.maxSteps 130
open TreeScan.Travel (size cat catNil)
open CompileTerm.Checked.Cursor (post state subState preNil atTail atHead splitPost atEnd)
variable {i t : Term n}
open TreeScan.Travel.Inputs.Test (termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {e p q r u v : Term n}
open TreeScan.Travel (fst snd pair)
open MinimumFold.Pack (bind)
open PathFold.Packed
open Loop (X I)
open TreeScan.Travel.Inputs
open TreeScan.Travel (Law catCons)
open Scan.MP
open Stopping
open Uniform.Fields.SeedScanner.Quote (Link)
open SourceProgram.Checked.AllowanceRead (target)
open Safe (apply3)


open MenuSaved (collect readRow layer)
variable {d₀ : Term n}

def list (k x : Term n) := Term.binary collect k x
def row (k x : Term n) := Term.binary readRow k x

def insert (k x : Term n) : Proof Δ (.eq (list (.unary .succ k) x)
    (cons (row k x) (list k x))) := by
  let xs : Fin 3 → Term n := Fin.cases k (Fin.cases (list k x) (Fin.cases x Fin.elim0))
  have a : Proof Δ (.eq (.app (.proj 0) xs) k) := .equation (.proj 0 xs)
  have b : Proof Δ (.eq (.app (.proj 1) xs) (list k x)) := .equation (.proj 1 xs)
  have c : Proof Δ (.eq (.app (.proj 2) xs) x) := .equation (.proj 2 xs)
  exact (recStep k x (.zero 1) layer).eqTrans
    (binaryComp .nodeCode _ _ xs (binaryComp readRow _ _ xs a c) b)

def cell (lt : Proof Δ (Internal.lower d₀ (.unary .succ i))) (x : Term n) :
    Proof Δ (.eq (list (.binary .sub d₀ i) x)
      (cons (row (.binary .sub d₀ (.unary .succ i)) x)
        (list (.binary .sub d₀ (.unary .succ i)) x))) :=
  (mapTwo collect (posDiff lt) (.refl _)).eqTrans (insert _ _)

def law (k x i : Term n) := Formula.imp (Internal.lower k i)
  (.eq (.binary Lists.drop i (list k x)) (list (.binary .sub k i) x))

theorem lawSub (σ : Fin n → Term m) :
    (law d₀ t i).subst σ = law (d₀.subst σ) (t.subst σ) (i.subst σ) := by
  simp only [law,Internal.lower,list,Formula.subst,Term.subst_binary,Term.subst_zero]

def start (k x : Term n) : Proof Δ (law k x .zero) :=
  .impIntro ((dropZero _).eqTrans (mapTwo collect (subZero k).symmEq (.refl x)))

def step (h : Proof Δ (law d₀ t i)) : Proof Δ (law d₀ t (.unary .succ i)) := by
  let A := Internal.lower d₀ (.unary .succ i)
  have lt : Proof (A :: Δ) A := assumeEq
  have r := (PRA.under A h).impElim (withinPrev lt)
  exact .impIntro ((dropNext _ _).eqTrans
    ((popMap (r.eqTrans (cell lt t))).eqTrans (popNode _ _)))

def run (k x i : Term n) : Proof Δ (law k x i) := by
  let A := law (rise k) (rise x) (.var 0)
  have h : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.eq _ _)) ?_ ?_
    · simp only [A,Formula.instantiate,lawSub,dropRise,Term.subst,Fin.cases_zero]
      exact start _ _
    · simp only [A,atSuccessor,lawSub,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (step (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,lawSub,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

def lookup (lt : Proof Δ (Internal.lower d₀ (.unary .succ i))) (x : Term n) :
    Proof Δ (.eq (.binary getDefault (list d₀ x) i)
      (row (.binary .sub d₀ (.unary .succ i)) x)) :=
  TreeScan.Env.atCons (((run d₀ x i).impElim (withinPrev lt)).eqTrans (cell lt x))

def savedAt {j : Term n}
    (lt : Proof Δ (Internal.lower (.binary .sub d₀ (.unary .succ i)) (.unary .succ j))) :
    Proof Δ (.eq (.binary getDefault (NumberSaved.saved d₀ i (.var (n := 1) 0)) j)
      (row (.binary .sub (.binary .sub d₀ (.unary .succ i)) (.unary .succ j))
        (NumberSaved.root d₀ i (.var (n := 1) 0)))) := lookup lt _

end TimeTravelZF.Arithmetic.Certificate.NumberSaved.Prefix
