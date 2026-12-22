import TimeTravelZF.CertificateSessionMinimumSeedProposalChosen
import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterRoot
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


open Dynamic.Session.PhysicalLaunch
open ProofPort (Stack statement stack)
open NumberSite.DynamicSite.Callback.MountedMenu (useBatch)
open MinimumFold.Pack (Expressible Frame)
open MinimumFold.Pack.ContextCode (Batch)
open Pattern (Slots)
open Uniform (hypotheses)
open Uniform.Fields.SeedScanner (Engines)
variable {F : Term 2 → Slot 2} {G : Term 2 → Term 2} {w : Term 2} {σ : Slots 2 31}
variable {L : HistoryInduction.Language} {d : Nat}



namespace ForEngine.Outer.Main
open Script.Scan
open Dynamic.Session
open TreeScan.Library
variable {t : Slot 2}

def resultAt (p q : Program 3) (u f l : Term n) :=
  let x := registerNode u
  let g := registerContext u
  Formula.imp (onLayer p q p u)
    (.conj (.eq x (unaryCell 1 (TreeScan.push f .zero) g l)) (TreeScan.present g f))

def rootAt (p q r : Program 3) (f l : Term n) :=
  let test := assembled p q r
  quoteFacts r l (TreeScan.push f .zero)
    (.unary (TreeScan.scan test) (TreeScan.lhs l)) (.unary (TreeScan.scan test) (TreeScan.rhs l))

def bridge (p q r : Program 3) (u f l : Term n) :=
  Formula.imp (resultAt p q u f l)
    (.imp (rootAt p q r f l) (.imp (Bridge.source (assembled p q r) u) (onLayer p q p u).neg))

def prove (room : Slot.ScanRoom t) (p q r : Program 3) (u f l : Term n) :
    Procedure t [] (bridge p q r u f l) := by
  let Γ := [onLayer p q p u,Bridge.source (assembled p q r) u,rootAt p q r f l,resultAt p q u f l]
  have on : Procedure t Γ (onLayer p q p u) := .logical (.premise .zero)
  have src : Procedure t Γ (Bridge.source (assembled p q r) u) := .logical (.premise (.succ .zero))
  have root : Procedure t Γ (rootAt p q r f l) := .logical (.premise (.succ (.succ .zero)))
  have read : Procedure t Γ (resultAt p q u f l) := .logical (.premise (.succ (.succ (.succ .zero))))
  have parsed := read.impElim on
  have child := quoted (x := l) (g := TreeScan.push f .zero) room.scan (FixedBook.middle (inner p q)) r root
  have gt := room.scan.wide
  have hit := BookRead.singleton gt room.books.cell (x := registerNode u) (g := registerContext u)
    (q := assembled p q r) (f := f) (l := l)
    (join gt parsed.conjLeft (join gt parsed.conjRight child))
  exact .impIntro (.impIntro (.impIntro (.impIntro (src.conjLeft.conjLeft.impElim hit))))

def ruleAt (fit : Space d) (room : Slot.VariableRoom 29 t) :
    Procedure t [] (bridge (leaf d) (choices fit) (outer fit)
      (.var (n := 3) 0) (.var 1) (.var 2)) :=
  prove room.lookup.book.room _ _ _ _ _ _

end ForEngine.Outer.Main
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode
