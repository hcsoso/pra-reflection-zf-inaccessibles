import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineLocal
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Rise
open Program PRLogic PRA Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded
open TreeScan TreeScan.Travel Script.Scan
open Parameter.ScanTable
open Parameter.ScanTable.Lift (rises)
open Dynamic.Session.Prune (branch)
open Transfer Aux Aux.Replay
set_option maxRecDepth 9000
set_option maxHeartbeats 400000
set_option pp.maxSteps 120
variable {n : Nat} {Δ : List (Formula n)} {S : Slot 2}
variable {p q r s t u : Program 3} {x y z : Term n}

open Inputs (passes ok)
open ScanTable.FixedLookup (Transfers positive)
def schema (p q : Program 3) := grows p q (.var (n := 2) 0)
def test (p q : Program 3) := Inputs.Test.code (schema p q)
def beforeAt (p q : Program 3) (x : Term n) := passes (test p q) x .zero

def lawAt (gt : 3 < S.arity) (p q : Program 3) (x : Term n) :
    Procedure S Δ (Gates.relates (grows p q x) (.binary (test p q) x .zero)) := by
  let σ := Scan.slots x .zero
  have r := Gates.reflect (slot := S) (Δ := Δ) gt σ (schema p q) ⟨trivial,trivial⟩
  simp only [schema,grows,rises,Formula.subst,Term.subst_unary,Term.subst_one,Term.subst] at r
  exact r

def earlierAt (gt : 3 < S.arity) (a : Procedure S Δ (beforeAt p q x))
    (lt : Procedure S Δ (Internal.lower x (.unary .succ y))) :
    Procedure S Δ (grows p q y) := by
  have pull : Procedure S Δ (.imp (beforeAt p q x)
      (.imp (Internal.lower x (.unary .succ y)) (beforeAt p q (.unary .succ y)))) :=
    .impIntro (.impIntro (Gates.below gt (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))
  exact (lawAt gt p q y).conjRight.impElim
    (Gates.tests gt ((pull.impElim a).impElim lt)).conjRight

structure Fits (h : Local p q) (S : Slot 2) : Prop where
  scan : Space S
  child : Slot.formulaPeak (children (.var (n := 1) 0)) < S.arity
  ready : h.width ≤ S.arity

def advance {h : Local p q} (room : Fits h S) (x : Term n) :
    Procedure S Δ (.imp (beforeAt p q x) (grows p q x)) := by
  let Ξ := TreeScan.accepted p x :: beforeAt p q x :: Δ
  have old : Procedure S Ξ (TreeScan.accepted p x) := .logical (.premise .zero)
  have before : Procedure S Ξ (beforeAt p q x) := .logical (.premise (.succ .zero))
  let gt := room.scan.wide
  let nz := positive gt old
  let lt := (childAt room.child x).impElim nz
  let change := h.row gt room.ready p q x (earlierAt gt before lt.conjLeft) (earlierAt gt before lt.conjRight)
  let hit := (Procedure.symm gt (openScan room.scan p x nz)).chainEq gt old
  exact .impIntro (.impIntro (.chainEq gt (openScan room.scan q x nz) (change.impElim hit)))

def allSteps {h : Local p q} (room : Fits h S) (x : Term n) :
    Procedure S Δ (beforeAt p q x) := by
  let A := beforeAt p q (.var (n := n+1) 0)
  let gt := room.scan.wide
  have b : Procedure S Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,beforeAt,passes,Inputs.bad,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_zero,Term.subst,Fin.cases_zero]
      exact .small gt (emptyPass (test p q) .zero)
    · simp only [A,beforeAt,passes,Inputs.bad,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_zero,Term.subst,Fin.cases_zero]
      let i := Term.var (n := n+1) 0
      let Γ := beforeAt p q i :: Δ.map Formula.weaken
      have a : Procedure S Γ (beforeAt p q i) := .logical (.premise .zero)
      have y := (lawAt gt p q i).conjLeft.impElim ((advance room i).impElim a)
      exact .impIntro (Entries.append gt a y)
  simpa only [A,beforeAt,passes,Inputs.bad,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_zero,Term.subst,Fin.cases_zero] using Procedure.allElim x b

def transfer {h : Local p q} (room : Fits h S) : Transfers S p q :=
  fun x => (advance room x).impElim (allSteps room x)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Rise
