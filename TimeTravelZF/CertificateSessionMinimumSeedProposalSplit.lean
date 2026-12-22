import TimeTravelZF.CertificateSessionMinimumSeedProposalCode

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction.Transfer
open TreeScan
open Slot (compiled peak)
open ScannerCode (fixedP)
variable {n : Nat} {Δ : List (Formula n)} {S : Slot n}
variable {x y z : Term n} {p q r : Program 3}
set_option maxHeartbeats 600000
set_option maxRecDepth 6000
set_option pp.maxSteps 180

open FixedLookup
open FixedLookup.NumberGate.LiteralPass (remainingThree)
open FixedLookup.NumberGate (truthAt)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Dynamic.Session.Prune (peel)
open FixedBook (full)
open Slot (registerNode registerContext)

def inner (leaf choices : Program 3) := TreeScan.eitherP leaf choices
def assembled (leaf choices table : Program 3) := FixedBook.full (inner leaf choices) table
def onLayer (leaf choices test : Program 3) (u : Term n) :=
  TreeScan.enabled test (Reader.scanner (inner leaf choices)) (registerNode u) (registerContext u)

def numbers (sheet : Program 3) (u : Term n) := noNumbers sheet u (keysOf finalSites)
def leavesAt (u : Term n) := absent u (ordinary finalSites)

/-- After the fixed lookup table has been checked there are two inner layers.
The same scanner is used to evaluate the children of both tests. -/
def branches (leaf choices table : Program 3) (u : Term n) :=
  let q := assembled leaf choices table
  Formula.imp (Slot.noSucc q u)
    (.imp (outerMiss (inner leaf choices) table u)
      (.imp (numbers q u) (.imp (leavesAt u)
        (.imp (onLayer leaf choices leaf u).neg (.imp (onLayer leaf choices choices u).neg
          (Slot.launchLaw q u .falsum))))))

def rule {t : Slot 2} {m : Nat} (room : Slot.VariableRoom m t) (leaf choices table : Program 3)
    (u : Term (m+2)) : Procedure t [] (branches leaf choices table u) := by
  let r := inner leaf choices
  let q := assembled leaf choices table
  let Γ := [remainingThree q u, truthAt u, noSets u, Bridge.source q u,
    (onLayer leaf choices choices u).neg, (onLayer leaf choices leaf u).neg, leavesAt u, numbers q u,
    outerMiss r table u, Slot.noSucc q u]
  have src : Procedure t Γ (Bridge.source q u) := .logical (.premise (.succ (.succ (.succ .zero))))
  have sets := ((passSets room.sets r table u).impElim
    ((discharge room.lookup r table u).impElim src)).impElim (.logical (.premise (.succ (.succ .zero))))
  have remaining := (reduceNumbers room.lookup r table room.numbers u).impElim sets
  have direct : Procedure t Γ (remainingThree q u) := .logical (.premise .zero)
  have old : Procedure t Γ (Slot.noSucc q u) :=
    .logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
  have tableOff : Procedure t Γ (outerMiss r table u) :=
    .logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
  have num : Procedure t Γ (numbers q u) :=
    .logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
  have leaves : Procedure t Γ (leavesAt u) :=
    .logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
  have first : Procedure t Γ (onLayer leaf choices leaf u).neg :=
    .logical (.premise (.succ (.succ (.succ (.succ (.succ .zero))))))
  have last : Procedure t Γ (onLayer leaf choices choices u).neg :=
    .logical (.premise (.succ (.succ (.succ (.succ .zero)))))
  have gt := room.lookup.book.room.scan.wide
  have hit := (((remaining.impElim (join gt old direct)).impElim tableOff).impElim num).impElim leaves
  have stop := last.impElim (peel gt first hit)
  exact .impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro
    (.impIntro (.impIntro (.impIntro (.impIntro stop)))))))))

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode
