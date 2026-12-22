import TimeTravelZF.CertificateSessionMinimumSeedSwitchGenerator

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

def slot (d : Nat) (a b c e f g : Term n) : Slot n :=
  ⟨d, fun
    | 0 => a
    | 1 => b
    | 2 => c
    | 3 => e
    | 4 => f
    | _+5 => g, fun _ => .numeral (program (.zero 1))⟩

variable {a b c e f g : Term n} {A B C E F G : Program 3}

def ok (ha : Proof Δ (symbolOk (.numeral 3) a)) (hb : Proof Δ (symbolOk (.numeral 3) b))
    (hc : Proof Δ (symbolOk (.numeral 3) c)) (he : Proof Δ (symbolOk (.numeral 3) e))
    (hf : Proof Δ (symbolOk (.numeral 3) f)) (hg : Proof Δ (symbolOk (.numeral 3) g)) :
    (slot d a b c e f g).Good Δ
  | 0 => ha
  | 1 => hb
  | 2 => hc
  | 3 => he
  | 4 => hf
  | _+5 => hg

def channels (A B C E F G : Program 3) : Nat → Program 3
  | 0 => A
  | 1 => B
  | 2 => C
  | 3 => E
  | 4 => F
  | _+5 => G

variable {m j : Nat}

mutual
  def expand (d : Nat) (v : Nat → Program 3) : {m : Nat} → Program m → Program m
    | _, .zero i => .zero i
    | _, .succ => .succ
    | _, .proj i => .proj i
    | _, @Program.comp q l p xs =>
      if z : l = 3 ∧ q = d then z.1.symm ▸ v (Slot.channel p)
      else .comp (expand d v p) (expandMany d v xs)
    | _, @Program.recNat j p q =>
      if Slot.recTag d p = none then .recNat (expand d v p) (expand d v q)
      else .zero (j+1)
  def expandMany (d : Nat) (v : Nat → Program 3) :
      {m j : Nat} → Arguments m j → Arguments m j
    | _, _, .nil => .nil
    | _, _, .cons p t => .cons (expand d v p) (expandMany d v t)
end

def specialize (d : Nat) (p : Program m) (A B C E F G : Program 3) :=
  expand d (channels A B C E F G) p

variable {ρ : Fin n → Nat}

theorem channelEval (ha : Pattern.eval ρ a = program A) (hb : Pattern.eval ρ b = program B)
    (hc : Pattern.eval ρ c = program C) (he : Pattern.eval ρ e = program E)
    (hf : Pattern.eval ρ f = program F) (hg : Pattern.eval ρ g = program G) (i : Nat) :
    Pattern.eval ρ ((slot d a b c e f g).symbols i) = program (channels A B C E F G i) := by
  match i with
  | 0 => exact ha
  | 1 => exact hb
  | 2 => exact hc
  | 3 => exact he
  | 4 => exact hf
  | _+5 => exact hg

theorem eval (ha : Pattern.eval ρ a = program A) (hb : Pattern.eval ρ b = program B)
    (hc : Pattern.eval ρ c = program C) (he : Pattern.eval ρ e = program E)
    (hf : Pattern.eval ρ f = program F) (hg : Pattern.eval ρ g = program G) (p : Program m) :
    Pattern.eval ρ ((slot d a b c e f g).code p) = program (specialize d p A B C E F G) := by
  unfold specialize
  induction p using Program.rec
      (motive_2 := fun _ _ xs => Pattern.eval ρ ((slot d a b c e f g).many xs) =
        Arithmetic.Certificate.args (expandMany d (channels A B C E F G) xs)) with
  | zero | succ | proj => exact numeralEval _ _
  | @comp q l p xs ih ix =>
    rw [Slot.code,expand]
    by_cases z : l = 3 ∧ q = d
    · rw [ite_eq_left (show (slot d a b c e f g).marked l q from z),dite_eq_left z]
      obtain ⟨rfl,rfl⟩ := z
      exact channelEval ha hb hc he hf hg _
    · rw [ite_eq_right (show ¬ (slot d a b c e f g).marked l q from z),dite_eq_right z]
      simp only [Fuel.compose,consEval,numeralEval,ih,ix]
      rfl
  | @recNat j p q ih iq =>
    rw [Slot.code,Slot.recOutput,expand]
    change (Pattern.eval ρ (match Slot.recTag d p with
      | none => recursion _ _
      | some i => RootCode.gate ((slot d a b c e f g).unarySymbols i))) = _
    cases z : Slot.recTag d p with
    | none =>
      simp only [ite_true,recursion,consEval,numeralEval,ih,iq]
      rfl
    | some i =>
      simp only [reduceCtorEq,ite_false]
      exact RootCode.gateEval ρ (numeralEval ρ _)
  | nil => rfl
  | cons _ _ ih ix =>
    rw [Slot.many,expandMany,consEval,ih,ix]
    rfl

end Six

end Switch
end PhysicalLaunch
end Session
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
