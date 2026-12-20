import TimeTravelZF.CertificateFrameCargo

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Arithmetic Arithmetic.Program PRLogic Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → checks
variable {n m k : Nat} {Δ : List (Formula n)} {b g c a idx : Term n} {pol : Program 3}

open Deduction Deduction.Permanent Deduction.Permanent.Merge.Reserve
open History History.Generate
open PRA PRA.Specialize TreeScan TreeScan.Travel.Grid Stopping
variable {s r z : Term n} {slot : Slot 2}
set_option maxHeartbeats 4000000

namespace Entries
open Inputs.Archive.Entries renaming valid → entryValid, step → entryStep, allAt → every
open Arithmetic.Certificate.Parameter.Gates (choose branchCheck tests)
variable {q r₀ t : Program 2} {x y i : Term n}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (frameOf)
open Script.Scan TreeScan.Library Inputs Inputs.Archive.Links
open Inaccessible.Induction.Transfer.Funded (Model)
open Frozen (guardedBy addressOf late original filterCode filteredAt requirement)
open Arithmetic.Certificate.Parameter.Gates (reflect relates)
variable {M : Model} {scanner : Program 3}
open Frozen (sourceArgs)
variable {p : Term n}

namespace Variable
open Arithmetic.Certificate.Symbolic (source inspector journal)
open Arithmetic.Certificate.Parameter.Slot (packedCost)
open TreeScan.Travel.Agreement
open TreeScan.Travel.Funding (demand)
variable {fuel other : Program 1}

def schema (fuel : Program 1) (scanner : Program 3) : Formula 6 :=
  source fuel scanner (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)

theorem free (fuel : Program 1) (scanner : Program 3) : QuantifierFree (schema fuel scanner) := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .falsum | exact .eq _ _

theorem instantiate (fuel : Program 1) (scanner : Program 3) (σ : Fin 6 → Term n) :
    (schema fuel scanner).subst σ =
      source fuel scanner (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) (σ 5) := by
  simp only [schema,Arithmetic.Certificate.Symbolic.source,nonzeroTerm,Formula.neg,TreeScan.provesAt,TreeScan.push,
    WidthScan.valid,WidthScan.run,WidthScan.key,WidthScan.reserve,plus,Env.live,
    Env.peak,Env.obj,Internal.lower,demand,Placement.summary,size,Travel.pair,fst,snd,
    Formula.subst,Term.subst_one,Term.subst_zero,Term.subst_binary,Term.subst_unary,Term.subst]

def entry (gt : 3 < slot.arity) (fuel : Program 1) (scanner : Program 3) (p z : Term n) :
    let σ := sourceArgs p z
    Procedure slot Δ (relates (source fuel scanner p (σ 1) (σ 2) (σ 3) (σ 4) (σ 5))
      (.app (Inputs.Test.code (schema fuel scanner)) σ)) := by
  have r := Arithmetic.Certificate.Parameter.Gates.testLaw (Δ := Δ) (by decide : 6 ≠ 3)
    gt (sourceArgs p z) _ (Inputs.Test.plainOf (free fuel scanner))
  rw [instantiate] at r
  exact r

variable {f l : Term n}

def shift {h j₀ y₀ ctx : Term n}
    (eq : ArithmeticRow Δ (.eq (.unary other h) (.unary fuel p)))
    (old : ArithmeticRow Δ (source fuel scanner p j₀ f l y₀ ctx)) :
    ArithmeticRow Δ (source other scanner h j₀ f l y₀ ctx) := by
  refine .impIntro ?_
  have a := ArithmeticRow.impElim (ArithmeticRow.under (nonzeroTerm l) old) (.logical (.premise .zero))
  have b := ArithmeticRow.conjRight a
  have c := ArithmeticRow.conjRight b
  exact .conjIntro (.conjLeft a) (.conjIntro (.conjLeft b)
    (.conjIntro (boundEq (ArithmeticRow.under _ eq.symmEq) (.refl _) (.conjLeft c)) (.conjRight c)))

end Variable
end Entries
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
