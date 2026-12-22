import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainGate
import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterApply
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
open Program Stopping PRLogic PRA Scan Assembly Coding Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Pattern (Slots Matches eval up)
open Template.Standard (Admissible)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open SeedInput
variable {n m r : Nat} {Δ : List (Formula n)}
set_option maxRecDepth 9000
set_option maxHeartbeats 130000


open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Template (Row)
open TreeScan Lowering
open Script.Scan (nonzeroTerm liveEq)
open ScannerCode (fixedP)
open Safe (args3 hit apply3)
open Slot (compiled peak)
open ScanTable
namespace Volumes
variable {S : Slot 2} {p q : Program 3} {x y z a g b u v : Term n}
variable {Γ : List (Formula 2)} {W G X Y Z A B C U V : Term 2}
set_option pp.maxSteps 120

def assembly (N P L E Z O C T X Y : Term 2) :=
  let node := PathCode.binary N
  let pair := PathCode.binary P
  PathCode.guard 3 T (node (pair O (pair (node O (node X Z)) C)) (pair (PathCode.unary L Y) Z))
    (PathCode.binary E C X)

def assemble (r : Room S) {N P L E Z O C T : Term 2}
    (nn : compiled S Γ N nodeCode) (pp : compiled S Γ P pairCode) (ll : compiled S Γ L lowerCode)
    (ee : compiled S Γ E contextMember) (zz : compiled S Γ Z (.zero 3))
    (oo : compiled S Γ O (constNat 3 1)) (cc : compiled S Γ C contextP)
    (tt : compiled S Γ T current) (l : compiled S Γ X p) (h : compiled S Γ Y q) :
    compiled S Γ (assembly N P L E Z O C T X Y) (rule p q) := by
  have gt := r.plain.scan.wide
  exact ScanTable.LaunchCode.guard r.plain tt
    (.two gt nn (.two gt pp oo (.two gt pp (.two gt nn oo (.two gt nn l zz)) cc))
      (.two gt pp (.one gt ll h) zz)) (.two gt ee cc l)

def constCode (x : Term n) := PathCode.binary x (fixedP (.zero 3)) (fixedP (.zero 3))

def code (r : Room S) (l : compiled S Γ (constCode X) p) (h : compiled S Γ (constCode Y) q) :
    compiled S Γ (ScannerCode.closed X Y) (rule p q) := by
  have gt := r.plain.scan.wide
  exact assemble r (.fixed nodeCode r.node) (.fixed pairCode r.pair)
    (.fixed lowerCode r.lower) (.fixed contextMember r.member)
    (.fixed (.zero 3) (Nat.lt_trans (by decide : 0 < 3) gt))
    (.fixed (constNat 3 1) r.plain.top) (.fixed contextP r.context) (.fixed current r.current) l h

end Volumes
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
