import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineEmbedLink
import TimeTravelZF.CertificateSessionMinimumSeedProposalMainLiteral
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
set_option maxHeartbeats 65000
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

open Lowering
open Uniform.Fields.SeedScanner
open Template (Row HistoryRow)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open ClaimCode.Path (fromEnv)
variable {g f l a b c : Term n}

open Template (pairMove)
open Safe (apply3)
open TreeScan.Travel.Inputs
open SourceProgram.Checked.AllowanceRead (target)
variable {Γ : List (Formula 2)} {A B C D E W U V : Term 2}



open Template.Standard (Admissible)
variable {g₀ : Term 2}

def precursor (p q r : Program 3) (u : Term n) :=
  Formula.imp (Bridge.source (assembled p q r) u) (onLayer p q p u).neg

def loaded (p q r : Program 3) (l : Term n) :=
  Formula.eq (.ternary r l (.unary (TreeScan.scan (assembled p q r)) (TreeScan.lhs l))
    (.unary (TreeScan.scan (assembled p q r)) (TreeScan.rhs l))) .one

def wrap (gt : 3 < t.arity) (X Y Z : Formula n) :
    Procedure t [] (.imp X (.imp Y (.imp Z (.conj X (.conj Y Z))))) := by
  have u : Procedure t [Z,Y,X] X := .logical (.premise (.succ (.succ .zero)))
  have v : Procedure t [Z,Y,X] Y := .logical (.premise (.succ .zero))
  have j : Procedure t [Z,Y,X] Z := .logical (.premise .zero)
  exact .impIntro (.impIntro (.impIntro (join gt u (join gt v j))))


end ForEngine.Outer.Main
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode
