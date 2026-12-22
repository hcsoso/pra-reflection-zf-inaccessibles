import TimeTravelZF.CertificateSessionMinimumSeedLayout
import TimeTravelZF.CertificatePathDirect
import TimeTravelZF.CertificateDenialFormula
import TimeTravelZF.BoundaryTISeedOrdinary

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program Stopping PRLogic PRA Scan Assembly Coding
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Inaccessible.Deduction.Permanent.Merge.Reserve
open History.Generate.Command
open Launch.BankSeed.Numerals.Batch
open Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller
open Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth
open Pattern (Slots Matches eval up)
open Template.Standard (Admissible)
open ClaimCode.Path.ArithmeticRead (direct directValid)
variable {n m r : Nat} {Δ : List (Formula n)}
set_option maxRecDepth 9000
set_option maxHeartbeats 750000
namespace SeedInput

def safe (w x : Term n) :=
  RootCode.guardTerm (.binary Expression.valid x w) x (.numeral Base.Equations.literal)

def safeOk (w x : Term n) : Proof Δ (expression w (safe w x)) := by
  refine TreeScan.Orient.split (expression w x) ?_ ?_
  · exact moveExpr (RootCode.yes _ _ (.logical (.premise .zero))) (.logical (.premise .zero))
  · exact moveExpr (RootCode.no _ _ (.logical (.premise .zero))) (literalOk _)

theorem safeEval (ρ : Fin n → Nat) {w x : Term n} (t : Term r)
    (hw : eval ρ w = r) (hx : eval ρ x = term t) : eval ρ (safe w x) = term t := by
  have v : eval ρ (.binary Expression.valid x w) =
      Expression.valid.eval (two (eval ρ x) (eval ρ w)) := rfl
  rw [hx,hw,(Expression.validIff _ _).mpr ⟨t,rfl⟩] at v
  exact (RootCode.guarded _ _ _ v).trans hx

theorem raisedUp (t : Term r) (d : Nat) :
    Substitution.raised d (term t) = term (up t d) := by
  induction d with
  | zero => rw [Pattern.upZero]; rfl
  | succ d ih =>
    rw [Substitution.raisedSucc,ih,Shift.mapTerm,Shift.zeroInsert]
    clear ih
    induction t with
    | var i => rfl
    | app f v ih =>
      simp only [Pattern.up,Term.rename,term] at *
      rw [funext ih]

theorem directEval (ρ : Fin n → Nat) (xs : Fin m → Term n) (i : Fin m) (t : Term r)
    (h : eval ρ (xs i) = term t) (d : Nat) : eval ρ (direct xs d i) = term (up t d) := by
  cases d with
  | zero => rw [Pattern.upZero]; exact h
  | succ d =>
    change Substitution.raised (eval ρ (Pattern.width .zero (d+1))) (eval ρ (xs i)) = _
    rw [RootCode.widthEval,h,show eval ρ .zero = 0 from rfl,Nat.zero_add,raisedUp]

def actualCode : Term 2 := safe width (.binary DenialCode.formP (.var 1) .zero)

theorem rawEval (m x : Nat) (p : Program 2) :
    eval (two m x) (Term.binary p (.var 1) .zero) = p.eval (two x 0) := rfl

theorem actualEval (T : Signed.Formula) (ok : T.arity ≤ m) :
    eval (two m T.code) actualCode =
    term (Transfer.Specialize.actual T (Reflection.variables m)) :=
  by
  unfold actualCode
  apply safeEval _ _ rfl
  rw [rawEval]
  exact DenialCode.formEq m 0 T ok

end SeedInput
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
