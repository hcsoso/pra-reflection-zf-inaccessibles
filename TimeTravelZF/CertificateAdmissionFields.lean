import TimeTravelZF.CertificateAdmissionGate

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Transfer.Funded (Model)
open Pattern (eval)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming combined → legacyGate
variable (z : Fields) (k : Nat)

def admission := Admission.extended (RootCode.gate z.test)
def retained := z.augmented k z.admission

def admissionOk : Proof hypotheses (symbolOk .one z.admission) :=
  Admission.extendedOk (RootCode.gateOk _)

def admissionLaw : Proof hypotheses (.eq (RootCode.gate z.admission) z.admission) :=
  RootCode.yes _ _ z.admissionOk

def retainedFormula (M : Model) (scanner : Program 3) :=
  Formula.conj (FamilyCode.journal k M scanner) (oldSites (Frozen.admitted M k) (.var 10))

theorem retainedEq (m : Nat) (M : Model) (ok : M.sentence.arity ≤ m) {scanner : Program 3}
    (h : z.Exact k m M ok scanner (legacyGate M k)) :
    eval (two m M.sentence.code) (z.retained k).journal =
      eval (two m M.sentence.code) (z.localForm k (retainedFormula k M scanner)) := by
  let ρ := two m M.sentence.code
  have a := z.inputEval k m M ok h
  have j := (RootCode.recordEval (w := FamilyCode.inner width) ρ _ rfl
    (h.2.2.trans (Pattern.formEval _ _ _ (Layout.slotsMatch k m M _ a) (FamilyCode.journal k M scanner)))).trans h.2.2
  have s := z.siteEval k z.admission
    (Admission.extendedEq m M k (RootCode.gateEval _ h.2.1))
  unfold localForm at s
  have e : eval ρ (z.retained k).log =
      eval ρ (z.localForm k (retainedFormula k M scanner)) := by
    change eval (two m M.sentence.code) (Assembly.conj z.journal (z.siteCode k z.admission)) =
      eval (two m M.sentence.code) (Assembly.conj
        (z.localForm k (FamilyCode.journal k M scanner))
        (z.localForm k (oldSites (Frozen.admitted M k) (.var 10))))
    simp only [Assembly.conj,Pattern.consEval,Pattern.numeralEval,s,localForm]
    rw [show eval (two m M.sentence.code) z.journal = _ from j]
  exact (RootCode.recordEval (w := FamilyCode.inner width) ρ _ rfl
    (e.trans (Pattern.formEval _ _ _ (Layout.slotsMatch k m M _ a) (retainedFormula k M scanner)))).trans e

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
