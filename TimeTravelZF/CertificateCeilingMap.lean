import TimeTravelZF.CertificateCeilingSave

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Admission.Verify
open Program Stopping Coding PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open TreeScan.Travel.Inputs
open TreeScan.Travel.Funding (required)
open Archive.Links (sourceF)
open Parameter.Gates
open Template (Row)
variable {n : Nat} {Γ : List (Formula n)} {S : Slot 2}
variable {p q : Program 1} {t x y z : Term n}
set_option maxHeartbeats 1200000

open Template (pairMove)
open SourceProgram.Checked.AllowanceRead (call)
open SourceProgram.Checked.NumeralOrder (bound)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open ClaimCode.Path (fromEnv)
open Slot (compiled peak)
variable {Δ : List (Formula 2)} {a b c w g r u : Term 2}

open SourceProgram.Checked.NumeralOrder (boundOk leftMove)
open ClaimCode.Matching (headArgs)
open Slot.compiled (two fixed)
namespace Ceiling

open AnswerCode.Route.Service (ρ rootWidth source)
open ClaimCode.Operand.Closure.Archive.Descent (sameExpr)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (header)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command (Launch.root)
variable {m : Nat} {k : Nat}

def plugCost (p : Program 1) (t : Term m) : Fin 2 → Term m :=
  Fin.cases (.unary p t) (Fin.cases t Fin.elim0)

theorem plugged (k : Nat) (p : Program 1) (t : Term m) :
    (physical k).subst (plugCost p t) =
      (header (Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.root
        k (.unary p t) t)).budget := by
  unfold physical
  simp only [Inaccessible.Deduction.Permanent.Merge.Reserve.History.header,
    TreeScan.Travel.fst,Term.subst_unary,Restart.Cutoff.rootSub]
  rfl

def marker (h : compiled S Δ (.binary (Fuel.price k) rootWidth source) p) (σ : Fin m → Term 2)
    (t : Term m) :
    Proof Δ (.eq (S.expr σ (.unary p t)) (price k (S.expr σ t))) :=
  (appMove h (S.expr σ t)).symmEq

def align (h : compiled S Δ (.binary (Fuel.price k) rootWidth source) p)
    (room : Slot.termPeak (physical k) < S.arity) (σ : Fin m → Term 2) (t : Term m) :
    Proof Δ (.eq (S.expr σ ((physical k).subst (plugCost p t)))
      (physicalAt k (S.expr σ t))) := by
  let U := S.plug (fun _ => σ) (plugCost p t)
  have e : ∀ j, Proof Δ (.eq (U 0 j) (roots k (S.expr σ t) j)) :=
    fun j => Fin.cases (marker h σ t) (Fin.cases (.refl _) (fun i => Fin.elim0 i)) j
  have q := S.plugTerm (fun _ => σ) (plugCost p t) (physical k)
  have v := (S.staticTerm (Δ := Δ) (U 0) _ room).symmEq.eqTrans (sameExpr _ _ e _)
  exact (congrArg (fun x => Proof Δ (.eq x (physicalAt k (S.expr σ t)))) q).mp v

end Ceiling
end TimeTravelZF.Arithmetic.Certificate.Admission.Verify
