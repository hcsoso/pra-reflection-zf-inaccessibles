import TimeTravelZF.CertificatePolicyLoad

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

def append (gt : 3 < slot.arity) (h : Procedure slot Δ (Inputs.passes q i x))
    (test : Procedure slot Δ (Inputs.ok q i x)) :
    Procedure slot Δ (Inputs.passes q (.unary .succ i) x) :=
  .chainEq gt (.impElim (.conjLeft (choose gt (branchCheck q i x))) test) h

def readAt (g i : Term n) := Term.binary getDefault g i

def eval (room : SeedRoom k slot) (q : Program 2) (g x i : Term n) :
    Procedure slot Δ (.eq (.binary (entryStep q) i (Travel.pair g x)) (.binary q (readAt g i) x)) := by
  let f : Fin 2 → Term n := Fin.cases i (Fin.cases (Travel.pair g x) Fin.elim0)
  have arg := ArithmeticRow.project (Δ := Δ) f 1
  have h := ArithmeticRow.binaryApp q (.binaryApp getDefault (.unaryApp .leftCode arg)
    (.project f 0)) (.unaryApp .rightCode arg)
  have gt := room.wide
  have fields := Procedure.unpack (Γ := Δ) room.fields (.small gt (.refl (Travel.pair g x)))
  exact .chainEq gt (.small gt h) (.binary gt q
    (.binary gt getDefault fields.conjLeft (.small gt (.refl _))) fields.conjRight)

def previous (room : SeedRoom k slot) (q : Program 2) (g x i : Term n)
    (r : Procedure slot Δ (Inputs.passes (entryStep q) (.unary .succ i) (Travel.pair g x))) :
    Procedure slot Δ (entryValid q x (readAt g i)) :=
  .chainEq room.wide (.symm room.wide (eval room q g x i)) (tests room.wide r).conjRight

def testBoth (q r t : Program 2) (g x y z i : Term n) :=
  Formula.imp (Inputs.passes (entryStep q) i (Travel.pair g x))
    (.imp (Inputs.passes (entryStep r) i (Travel.pair g y))
      (Inputs.passes (entryStep t) i (Travel.pair g z)))

def Point (slot : Slot 2) (q r t : Program 2) (x y z : Term n) :=
  ∀ {Γ : List (Formula n)} (v : Term n), Procedure slot Γ (entryValid q x v) →
    Procedure slot Γ (entryValid r y v) → Procedure slot Γ (entryValid t z v)

def next (room : SeedRoom k slot) (point : Point slot q r₀ t x y z) (g i : Term n) :
    Procedure slot Δ (.imp (testBoth q r₀ t g x y z i)
      (testBoth q r₀ t g x y z (.unary .succ i))) := by
  let P := Inputs.passes (entryStep q) (.unary .succ i) (Travel.pair g x)
  let Q := Inputs.passes (entryStep r₀) (.unary .succ i) (Travel.pair g y)
  let Γ := Q :: P :: testBoth q r₀ t g x y z i :: Δ
  have left : Procedure slot Γ P := .logical (.premise (.succ .zero))
  have right : Procedure slot Γ Q := .logical (.premise .zero)
  have both := point _ (previous room q g x i left) (previous room r₀ g y i right)
  have gt := room.wide
  refine .impIntro (.impIntro (.impIntro (append gt ?_ ?_)))
  · exact .impElim (.impElim (.logical (.premise (.succ (.succ .zero))))
      (tests gt left).conjLeft) (tests gt right).conjLeft
  · exact .chainEq gt (eval room t g z i) both

end Entries

end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
