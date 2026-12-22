import TimeTravelZF.CertificateSessionMinimumSeedPair
import TimeTravelZF.CertificateSessionMinimumProposal
import TimeTravelZF.TripSuffix

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold.Selection
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel (cat catNil)
open Template (HistoryRow)
open Candidate (flag parameter)
variable {n : Nat} {Δ : List (Formula n)}
variable (P : Scheme) (admit pack : Program 2) (K x z : Term n)

/-- Discard only the variable prefix. Test the full list. -/
def test := flag admit pack (cat x K) z
def prefixOf := RootCode.guardTerm (test admit pack K x z) x .zero
def full := cat (prefixOf admit pack K x z) K
def Row (Δ : List (Formula n)) (xs : Term n) :=
  let p := parameter pack xs z
  HistoryRow P.language Δ (.unary P.width p) (.unary P.context p) (P.result xs p)

def transport {a b : Term n} (e : Proof Δ (.eq a b)) (r : Row P pack z Δ a) :
    Row P pack z Δ b := by
  let d := mapTwo pack e (Proof.refl z)
  exact ⟨r.code,r.check.eqTrans (mapTwo .nodeCode (mapOne P.width d)
    (mapTwo .nodeCode (mapOne P.context d) (mapTwo P.claim e d)))⟩

def merge {L : HistoryInduction.Language} {w g a : Term n} (t : Term n)
    (y : HistoryRow L (Formula.eq t .one :: Δ) w g a)
    (f : HistoryRow L ((Formula.eq t .one).neg :: Δ) w g a) :
    HistoryRow L Δ w g a := by
  let B := Formula.eq t .one
  refine ⟨RootCode.guardTerm t y.code f.code, TreeScan.Orient.split B ?_ ?_⟩
  · have h : Proof (B :: Δ) B := .logical (.premise .zero)
    exact (mapOne (course (Scan.step (rules L).scanner))
      (RootCode.yes y.code f.code h)).eqTrans y.check
  · have h : Proof (B.neg :: Δ) B.neg := .logical (.premise .zero)
    exact (mapOne (course (Scan.step (rules L).scanner))
      (RootCode.no y.code f.code h)).eqTrans f.check

/-- The earlier pass can use a different packer. Recompute its parameter
    from the same selected list in both branches. -/
def preserve (other : Program 2)
    (yes : let B := Formula.eq (test admit pack K x z) .one
           Proof (B :: Δ) B → Row P other z (B :: Δ) (cat x K))
    (fixed : Row P other z [] K) : Row P other z Δ (full admit pack K x z) := by
  let t := test admit pack K x z
  let B := Formula.eq t .one
  refine merge t ?_ ?_
  · have h : Proof (B :: Δ) B := .logical (.premise .zero)
    exact transport P other z (mapTwo Lists.append (RootCode.yes x .zero h).symmEq (.refl K)) (yes h)
  · have h : Proof (B.neg :: Δ) B.neg := .logical (.premise .zero)
    have e := (mapTwo Lists.append (RootCode.no x .zero h) (.refl K)).eqTrans (catNil K)
    exact transport P other z e.symmEq ⟨fixed.code,PRA.embed fixed.check (Specialize.empty _)⟩

def generate (T : (Filter.install Candidate.base admit P).Templates)
    (fixed : Row P pack z [] K) : Row P pack z Δ (full admit pack K x z) :=
  preserve P admit pack K x z pack (fun h =>
    (Filter.install Candidate.base admit P).generate T h) fixed

def retained (first : Program 2) (T : (Filter.install Candidate.base admit P).Templates)
    (fixed : Row P first z [] K) :
    Row P first z Δ (full admit pack K (prefixOf admit first K x z) z) :=
  preserve P admit pack K (prefixOf admit first K x z) z first
    (fun _ => generate P admit first K x z T fixed) fixed

open Pattern (eval)
theorem unchanged {ρ : Fin n → Nat} {Γ : Ctx}
    (hx : eval ρ (cat x K) = AddressCode.ctxCode Γ)
    (h : ∀ A ∈ Γ, admit.eval (two (formulaCode A) (eval ρ (parameter pack (cat x K) z))) = 1) :
    eval ρ (prefixOf admit pack K x z) = eval ρ x := by
  apply RootCode.guarded
  rw [test,flag,TupleCode.binaryEval,hx]
  exact Candidate.allValid admit Γ _ h

end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Selection
