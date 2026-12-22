import TimeTravelZF.CertificateSessionPriceFloor

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.PriceFloor

open Arithmetic Arithmetic.Program PRLogic PRA Arithmetic.Certificate Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal TreeScan TreeScan.Travel
open Inaccessible.Deduction.Permanent.Merge.Reserve
open History History.Generate.Command
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded
open Permit.Collect
open Aux.Replay (sourceGrade)
open Travel.Funding (demand required)
open TreeScan.ClosedUse (form)
open Slot (packedCost)
variable {n : Nat} {Γ : List (Formula n)} {S : Slot 2} {D : Session}
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

/-- Project the root's three left fields so the price schema can omit the whole root program. -/
def readBudget (wide : 3 < S.arity) (k : Nat) (c a : Term n) :
    Procedure S Γ (.eq (History.header (Launch.root k c a)).budget (Launch.limit c)) := by
  have room : Slot.formulaPeak Procedure.fieldSchema < S.arity :=
    Nat.lt_of_lt_of_le (by decide : Slot.formulaPeak Procedure.fieldSchema < 4) wide
  exact .first room (.first room (.first room (.small wide (.refl (Launch.root k c a)))))

def smallLaw (A : Aux.F) : Formula 1 :=
  Formula.imp (Internal.lower (.var 0) (.numeral 35))
    (Internal.lower (Launch.limit (.var 0)) (.unary .succ (required (form A))))

def smallProof (A : Aux.F) (cost : sourceGrade A + 1 ≤ 34) : Proof [] (smallLaw A) := by
  let Δ := [Internal.lower (.var (n := 1) 0) (.numeral 35)]
  have paid : Proof Δ (Internal.lower (.var 0) (.numeral 35)) := .logical (.premise .zero)
  have upper := Proof.conjRight (quoteRank (Δ := Δ) A)
  have room := Raise.numeralLe (Δ := Δ) _ _ cost
  have cover := extendBound paid (incBound (extendBound room (incBound upper)))
  exact .impIntro (withinNext (withinNext (withinNext cover)))

def chargeAt (ch : Channel S D) (wide : 3 < S.arity) (A : Aux.F) (cost : sourceGrade A + 1 ≤ 34)
    (room : Slot.formulaPeak (smallLaw A) < 4) (a : Term n) :
    Procedure S Γ (Internal.lower (History.header (packed D.fuel D.k a)).budget
      (.unary .succ (required (form A)))) := by
  let c := Term.unary (packedCost D.fuel) a
  let σ : Fin 1 → Term n := Fin.cases c Fin.elim0
  have rule : Procedure S Γ ((smallLaw A).subst σ) :=
    .fixed σ (smallProof _ cost) (Nat.lt_of_lt_of_le room wide)
  simp only [smallLaw,Internal.lower,Formula.subst,Term.subst_binary,History.numberSubst,
    Term.subst,Launch.limit,Launch.amount,required,form,Term.subst_unary,Term.subst_zero] at rule
  exact .bound wide (.symm wide (readBudget wide D.k c a)) (.small wide (.refl _))
    (rule.impElim (packedFuel ch wide a))

theorem callbackFits (q : Callback) : Slot.formulaPeak (smallLaw q.source) < 4 := by
  cases q <;> decide

theorem requestFits (q : Request) : Slot.formulaPeak (smallLaw q.body) < 4 := by
  cases q <;> decide

def paid (ch : Channel S D) (wide : 3 < S.arity) (q : Callback) (a : Term n) :
    Procedure S Γ (Internal.lower (History.header (packed D.fuel D.k a)).budget
      (.unary .succ (required (form q.source)))) :=
  chargeAt ch wide q.source q.cost (callbackFits q) a

def forRequest (ch : Channel S D) (wide : 3 < S.arity) (q : Request) (a : Term n) :
    Procedure S Γ (Internal.lower (History.header (packed D.fuel D.k a)).budget
      (.unary .succ (required (form q.body)))) :=
  chargeAt ch wide q.body q.cost (requestFits q) a

def forBook (ch : Channel S D) (wide : 3 < S.arity) (q : Callback) (a : Term n) :
    Procedure S Γ (Internal.lower (History.header (packed D.fuel D.k a)).budget
      (required (form q.source))) := by
  let N := (History.header (packed D.fuel D.k a)).budget
  let y := required (form q.source) (n := n)
  have h := Service.retain (Δ := Γ) (Nat.lt_of_lt_of_le Service.retainSmall wide) N y y
  exact (h.impElim (paid ch wide q a)).impElim (Service.reflexive wide y)

end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.PriceFloor
