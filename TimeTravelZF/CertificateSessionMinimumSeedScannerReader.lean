import TimeTravelZF.CertificateSessionMinimumSeedScannerLift

import TimeTravelZF.CertificateSessionMinimumSeedScannerSafe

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
set_option maxHeartbeats 1000000

open Transfer


open TreeScan.Travel.Inputs.Test (termEq)
open TreeScan.Travel.Inputs
open TreeScan.Travel.Agreement
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
namespace Safe

open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open ScanTable
open Template (Ambient Row)


open TreeScan.Travel (pair fst snd)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate (leftField rightField)


open ScannerCode (includeBooks basics literals fixedP)
open Aux Aux.Replay
variable {w g x a b c : Term n}

structure Accepted (Δ : List (Formula n)) (w g a b c x : Term n) where
  ok : Proof Δ (symbolOk (.numeral 3) x)
  yes : Row Δ w g (hit x a b c)

variable (ctx : Proof Δ (envOk w g)) (ha : Proof Δ (expression w a))
  (hb : Proof Δ (expression w b)) (hc : Proof Δ (expression w c))

include ctx ha hb hc

def wrap (p : Program 3) (r : Accepted Δ w g a b c x) :
    Accepted Δ w g a b c (PathCode.either 3 (fixedP p) x) :=
  ⟨SeedSymbols.either (fixedSymbol p) r.ok, Bundle.liftRight ctx (fixedSymbol p) r.ok ha hb hc r.yes⟩

def books (bs : List Book) (r : Accepted Δ w g a b c x) :
    Accepted Δ w g a b c (includeBooks x bs) := by
  match bs with
  | [] => exact r
  | b :: bs => exact wrap ctx ha hb hc (TreeScan.ClosedUse.rule b.closed) (books bs r)

def common (r : Accepted Δ w g a b c x) :
    Accepted Δ w g a b c (basics x) :=
  wrap ctx ha hb hc TreeScan.witnessRule (wrap ctx ha hb hc TreeScan.unpackRule
    (wrap ctx ha hb hc (TreeScan.Keep.rule 2) r))

def derivations (r : Accepted Δ w g a b c x) :
    Accepted Δ w g a b c (literals x) :=
  wrap ctx ha hb hc (Literal.rule Literal.successorBody)
    (wrap ctx ha hb hc TreeScan.Inst.rule (wrap ctx ha hb hc TreeScan.splitRule
      (wrap ctx ha hb hc TreeScan.cutRule (wrap ctx ha hb hc TreeScan.clashRule r))))

def reader (hx : Proof Δ (symbolOk (.numeral 3) x)) (r : Row Δ w g (hit x a b c)) :
    Row Δ w g (hit (ScannerCode.scanner x) a b c) :=
  (books ctx ha hb hc transferBooks (derivations ctx ha hb hc
    (common ctx ha hb hc ⟨hx,r⟩))).yes

omit ctx ha hb hc

def arm (k : Nat) (u : Term 2) := PathCode.either 3 (ScannerCode.closed bad (address u)) (menu k)

variable {Γ : List (Formula 2)} {W G X Y Z : Term 2}

def menuReader (k : Nat) (u : Term 2) (h : Proof Γ (envOk W G))
    (l : Proof Γ (expression W X)) (m : Proof Γ (expression W Y)) (r : Proof Γ (expression W Z))
    (p : Row Γ W G (hit (menu k) X Y Z)) :
    Row Γ W G (hit (ScannerCode.scanner (arm k u)) X Y Z) := by
  have yes := SeedSymbols.closed (checkedBinary (Δ := Γ) (.binary BookCode.bad (.var 0) (.var 1)))
    (checkedBinary (OpenCode.assemble u))
  have tail := valid (Δ := Γ) (Specialize.extra k) (.var (n := 2) 0) (.var 0) (.var 1)
  exact reader h l m r (SeedSymbols.either yes tail) (Bundle.liftRight h yes tail l m r p)

end Safe
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
