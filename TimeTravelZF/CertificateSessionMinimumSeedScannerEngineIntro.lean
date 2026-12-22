import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineUnary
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
set_option maxHeartbeats 450000
set_option pp.maxSteps 120
namespace Unary
variable {Γ : List (Formula 2)} {W G X Y Z U A B C : Term 2}

open TreeScan
variable {j : Nat} {q : Program 3} {D : Term 2}

def close (ctx : Proof Γ (envOk W G)) (u : Proof Γ (symbolOk (.numeral 3) U))
    (hx : Proof Γ (expression W X)) (ha : Proof Γ (expression W A))
    (hb : Proof Γ (expression W B)) (hc : Proof Γ (expression W C))
    (child : Row Γ W G (reads U B C))
    (nz : Row Γ W G (Safe.live X)) (same : Row Γ W G (Safe.context X A))
    (eq : Row Γ W G (equals (Safe.left X) B))
    (step : let Y := probe U (Safe.left X)
            let Z := probe U (Safe.right X)
            Proof Γ (expression W Y) → Proof Γ (expression W Z) →
              Row Γ W G (Safe.context B C) → Row Γ W G (chosen U (Safe.left X)) →
              Row Γ W G (hit U X Y Z)) : Row Γ W G (reads U X A) := by
  have l := Pattern.exprProof (fun _ : Fin 1 => X) (fun _ => hx) (lhs (.var 0))
  have r := Pattern.exprProof (fun _ : Fin 1 => X) (fun _ => hx) (TreeScan.rhs (.var 0))
  let p := recover ctx u hb hc child
  let h := step (probeOk u l) (probeOk u r) p.1 (rebase ctx u l hb eq p.2)
  exact enter ctx u hx ha same (accept ctx u hx nz h)

def cell (j : Nat) (a g l : Term 2) :=
  Pattern.expr (four a g l l) (unaryCell j (.var 0) (.var 1) (.var 2))

def closeCell (j : Nat) (ctx : Proof Γ (envOk W G)) (u : Proof Γ (symbolOk (.numeral 3) U))
    (ha : Proof Γ (expression W A)) (hb : Proof Γ (expression W B))
    (hc : Proof Γ (expression W C)) (hd : Proof Γ (expression W D))
    (child : Row Γ W G (reads U C D))
    (step : let X := cell j A B C
            let Y := probe U (Safe.left X)
            let Z := probe U (Safe.right X)
            Proof Γ (expression W X) → Proof Γ (expression W Y) → Proof Γ (expression W Z) →
              Row Γ W G (Safe.context C D) → Row Γ W G (chosen U (Safe.left X)) →
              Row Γ W G (hit U X Y Z)) : Row Γ W G (reads U (cell j A B C) B) := by
  let x := unaryCell j (.var (n := 4) 0) (.var 1) (.var 2)
  let σ := four A B C C
  let v := directValid (fourOk ha hb hc hc)
  let g := ClaimCode.Path.fromEnv ctx
  have a : Proof [] (nonzeroTerm x) := liveEq (nodeEq _ _).symmEq (.succNotZero _)
  have b : Proof [] (.eq (TreeScan.ctx x) (.var 1)) := cellContext _ _ _ _ _
  have c : Proof [] (.eq (lhs x) (.var 2)) := cellLeft _ _ _ _ _
  have h := Pattern.exprProof σ (fourOk ha hb hc hc) x
  exact close ctx u h hb hc hd child (Template.Standard.applyFixed v g a)
    (Template.Standard.applyFixed v g b) (Template.Standard.applyFixed v g c) (step h)

def pass {v : Fin 4 → Term 2} (ctx : Proof Γ (envOk W G))
    (ok : ∀ j, Proof Γ (expression W (v j)))
    (hy : Proof Γ (expression W Y)) (hz : Proof Γ (expression W Z))
    {p c x : Formula 6}
    (pos : Row Γ W G (Pattern.form (direct (Old.xs v Y Z)) p))
    (eq : Row Γ W G (Pattern.form (direct (Old.xs v Y Z)) c))
    (one : Row Γ W G (equals Y Cut.unitCode))
    (law : Proof [] (.imp p (.imp c (.imp (.eq (.var 4) .one) x)))) :
    Row Γ W G (Pattern.form (direct (Old.xs v Y Z)) x) := by
  have all := directValid (xs := Old.xs v Y Z)
    (Fin.cases (ok 0) (Fin.cases (ok 1) (Fin.cases (ok 2) (Fin.cases (ok 3)
      (Fin.cases hy (Fin.cases hz (fun j => Fin.elim0 j)))))))
  let r := Template.Standard.applyFixed all (ClaimCode.Path.fromEnv ctx) law
  have done := Pattern.formProof all.valid x
  have mid := arrowOk (Pattern.formProof all.valid (.eq (.var 4) .one)) done
  have start := arrowOk (Pattern.formProof all.valid c) mid
  exact ⟨_,applyRow ctx done (applyRow ctx mid (applyRow ctx start r.check pos.check) eq.check) one.check⟩

end Unary
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
