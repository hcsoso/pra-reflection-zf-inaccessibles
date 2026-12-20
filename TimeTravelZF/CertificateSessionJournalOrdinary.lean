import TimeTravelZF.CertificateSessionScanLive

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


open Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
open Cert.Vault.Special.Mixed (selectLive)

def conditional (x y : Term n) := Formula.imp (nonzeroTerm x)
  (.eq (.ternary .ifZero x y .one) .one)

def bypass (gt : 3 < slot.arity) (x y : Term n) (live : Procedure slot Δ (nonzeroTerm x)) :
    Procedure slot Δ (.eq (.ternary .ifZero x y .one) .one) := by
  let A : Formula 2 := conditional (.var 0) (.var 1)
  let σ : Fin 2 → Term n := Fin.cases x (Fin.cases y Fin.elim0)
  have b : Slot.formulaPeak A < 4 := by decide
  have rule : Proof [] A := .impIntro (selectLive _ _ (.logical (.premise .zero)))
  have h : Procedure slot Δ (A.subst σ) := .fixed σ rule (Nat.lt_of_lt_of_le b gt)
  simp only [A,conditional,nonzeroTerm,Formula.neg,Formula.subst,Term.subst_ternary,Term.subst_one,
    Term.subst_zero,Term.subst] at h
  exact h.impElim live

def testTail (gate : Program 1) (z : Term n) :=
  Term.ternary .ifZero (fst (snd (snd (snd (snd (fst (snd (snd z)))))))) .zero (.unary gate z)

def testEval (gate : Program 1) (z : Term n) :
    ArithmeticRow Δ (.eq (.binary (oldTest gate) z .zero)
      (.ternary .ifZero (addressOf z) (testTail gate z) .one)) := by
  let σ : Fin 2 → Term n := Fin.cases z (Fin.cases .zero Fin.elim0)
  have item := ArithmeticRow.project (Δ := Δ) σ 0
  have id := ArithmeticRow.unaryApp .leftCode (.unaryApp .rightCode (.unaryApp .rightCode item))
  have last := ArithmeticRow.unaryApp .rightCode (.unaryApp .rightCode (.unaryApp .rightCode id))
  exact .ternaryApp .ifZero (.unaryApp .leftCode last)
    (.ternaryApp .ifZero (.unaryApp .leftCode (.unaryApp .rightCode last))
      ⟨.equation (.zero σ),fun _ _ => trivial⟩ (.unaryApp gate item)) (.numeral σ 1)

def ordinary (room : SeedRoom k slot) (gate : Program 1) (g z a : Term n)
    (old : Procedure slot Δ (oldSites gate g))
    (live : Procedure slot Δ (nonzeroTerm (addressOf z))) :
    Procedure slot Δ (.conj (oldSites gate (Travel.snoc g z)) (guardedBy z (original a))) := by
  have gt := room.wide
  refine join gt (extendLog room _ _ _ _ old (.chainEq gt (.small gt (testEval gate z))
    (bypass gt _ _ live))) ?_
  exact .impElim (.small gt (.impIntro (.impIntro (.absurd
    (.impElim (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))))) live

end Entries
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded