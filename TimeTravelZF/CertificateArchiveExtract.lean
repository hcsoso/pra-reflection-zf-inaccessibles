import TimeTravelZF.CertificateArchiveClaim
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ClaimCode.Operand.Closure.Archive
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal TreeScan Library
open TreeScan.Travel TreeScan.Travel.Agreement Script.Scan
open TreeScan.Travel.Agreement.ProofTree.Depth
open Inputs.Archive.Links.Cert.Vault.Correspondence (agreement)
open Inputs.Archive Inputs.Archive.Links
open Inputs ProofTree
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy
open Ledger
open Inaccessible.Induction
open NumericBridge.Tower (Site)
variable {n : Nat} {Δ : List (Formula n)} {G : Site n} {u f x c z a b t : Term n}
set_option maxHeartbeats 320000


open Template (Row)
open Path.ArithmeticRead (direct directValid)
open Path (unary fromEnv)
open SourceProgram (value valueOk)
variable {w g : Term n}

namespace Descent
variable {k : Nat} {r : Fin 6 → Term n}

open Nested.Shelf.Store (frameOf)
open Provenance (inputAt)
variable {m : Nat} {d : Term n}


def agreeMove (z t : Term n) (e : Proof Δ (.eq d a)) :
    Proof Δ (.eq (agreesAt d z t) (agreesAt a z t)) :=
  sameDirect (σ := Fin.cases d (Fin.cases z (Fin.cases t Fin.elim0)))
    (τ := Fin.cases a (Fin.cases z (Fin.cases t Fin.elim0)))
    (Fin.cases e (Fin.cases (.refl z) (Fin.cases (.refl t) (fun j => Fin.elim0 j))))
    (claimLink (.var 0) (.var 1) (.var 2))

open Provenance
open Parameter (Slot)
open Uniform.Fields (receiverAddress)

def stage (k : Nat) :=
  let s := Full.decodeAll (Term.var (n := 29))
  (afterSite k (Full.contextAt Term.var) s.current s.receiverTree (.var 27) s.log).update s.log

def copiedFrame (k : Nat) :=
  let s := Full.decodeAll (Term.var (n := 29))
  Nested.Right.moved k (pivot s.receiverTree) s.frame

def copiedBody := (Full.decodeAll (Term.var (n := 29))).body
def copiedTree (k : Nat) :=
  let s := Full.decodeAll (Term.var (n := 29))
  copyAt k (Full.contextAt Term.var) s.receiverTree s.argumentTree
def copiedValue (k : Nat) := ProofTree.Move.proofAt (copiedTree k)

variable {σ : Pattern.Slots n 29}
def field (σ : Pattern.Slots n 29) (t : Term 29) := Pattern.expr (σ 0) t
def region (k : Nat) (σ : Pattern.Slots n 29) := fun i => field σ (world (stage k) i)

def extract (s : Slot n) (cap : Slot.formulaPeak (Frozen.Transit.copyLaw k) < s.arity)
    (v : Pattern.Valid Δ w σ) (p : Row Δ w g (s.form σ (Frozen.Transit.copied k))) :
    Copied Δ w g k (region k σ) (field σ (copiedFrame k)) (field σ copiedBody)
      (field σ (copiedValue k)) (field σ (copiedTree k)) (field σ receiverAddress) := by
  have low : Slot.formulaPeak (Frozen.Transit.copied k) < s.arity :=
    Nat.lt_of_le_of_lt (Nat.le_max_right _ _) cap
  exact decode σ (stage k) (copiedFrame k) copiedBody (copiedValue k) (copiedTree k)
    receiverAddress v (p.cast (s.staticForm σ _ low).symmEq)

end Descent
end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Operand.Closure.Archive