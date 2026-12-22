import TimeTravelZF.CertificateSessionMinimumSeedSwitchSix

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
open Inaccessible.Deduction.Permanent.Merge.Reserve
open Service (dispatch test symbolicGate byCases constant deny retain retainSmall reflexive stopLaw)
variable {n : Nat} {Δ : List (Formula n)}
variable {a t u v j table : Term n}
set_option maxHeartbeats 520000

namespace Session
variable {D : Session}

namespace PhysicalLaunch
variable {d : Nat}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric
open ScanTable.FixedLookup.NumberGate (fires combine evaluateGate off toGate quiet)
set_option maxRecDepth 8192
set_option pp.maxSteps 150


open ScanTable.FixedLookup.NumberGate (args)


open ScanTable.FixedLookup
namespace Switch


namespace Six
open Arithmetic.Certificate Scan Assembly
open Pattern (consEval numeralEval)

open TreeScan.Travel.Inputs
open Slot (compiled)
open Pattern (substNum)
variable {a b c e f g : Term n} {m : Nat}

theorem substitution (σ : Fin n → Term m) :
    PathFold.Packed.Rename.slot σ (slot d a b c e f g) =
      slot d (a.subst σ) (b.subst σ) (c.subst σ) (e.subst σ) (f.subst σ) (g.subst σ) := by
  unfold PathFold.Packed.Rename.slot slot
  congr 1
  · funext i
    match i with
    | 0 | 1 | 2 | 3 | 4 | _+5 => rfl
  · funext _
    exact substNum _ _

theorem subCode (p : Program 3) (σ : Fin n → Term m) :
    ((slot d a b c e f g).code p).subst σ =
      (slot d (a.subst σ) (b.subst σ) (c.subst σ) (e.subst σ) (f.subst σ) (g.subst σ)).code p := by
  rw [PathFold.Packed.Rename.subCode,substitution]

def compiler (d : Nat) (a b c e f g : Term 3) (p : Program 3) :=
  Test.term ((slot d a b c e f g).code p)

variable {A B C E F G : Term 3}

def rendered (p : Program 3) (σ : Fin 3 → Term n) :
    compiled (slot d (A.subst σ) (B.subst σ) (C.subst σ) (E.subst σ) (F.subst σ) (G.subst σ)) Δ
      (.app (compiler d A B C E F G p) σ) p := by
  have h := Test.termEq (Δ := Δ) σ ((slot d A B C E F G).code p)
  rw [subCode] at h
  exact h

def protectedCode {S : Slot n} {p : Program 3} (ok : S.Good Δ) (h : compiled S Δ a p) :
    compiled S Δ (RootCode.guardThree a) p := by
  have valid : Proof Δ (symbolOk (.numeral 3) a) := SeedSymbols.move h (Slot.valid ok p)
  exact (RootCode.yes _ _ valid).eqTrans h

end Six

end Switch
end PhysicalLaunch
end Session
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
