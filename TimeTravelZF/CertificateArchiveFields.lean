import TimeTravelZF.CertificateArchiveLaws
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
set_option maxHeartbeats 1800000


open Template (Row)
open Path.ArithmeticRead (direct directValid)
open Path (unary fromEnv)
open SourceProgram (value valueOk)
variable {w g : Term n}

namespace Descent
variable {k : Nat} {r : Fin 6 → Term n}

def args (r : Fin 6 → Term n) (u f x c z t a b : Term n) : Fin 14 → Term n :=
  Fin.cases (r 0)
    (Fin.cases (r 1)
    (Fin.cases (r 2)
    (Fin.cases (r 3)
    (Fin.cases (r 4)
    (Fin.cases (r 5)
    (Fin.cases (u)
    (Fin.cases (f)
    (Fin.cases (x)
    (Fin.cases (c)
    (Fin.cases (z)
    (Fin.cases (t)
    (Fin.cases (a)
    (Fin.cases (b)
    (Fin.elim0))))))))))))))

structure Valid (Δ : List (Formula n)) (w : Term n) (r : Fin 6 → Term n)
    (u f x c z : Term n) where
  world : ∀ i, Proof Δ (expression w (r i))
  owner : Proof Δ (expression w u)
  source : Proof Δ (expression w f)
  payload : Proof Δ (expression w x)
  proofTree : Proof Δ (expression w c)
  receiver : Proof Δ (expression w z)

def Valid.admit (v : Valid Δ w r u f x c z)
    (ht : Proof Δ (expression w t)) (ha : Proof Δ (expression w a)) (hb : Proof Δ (expression w b)) :
    Template.Standard.Admissible Δ (direct (args r u f x c z t a b)) w := by
  apply directValid
  intro i
  exact Fin.cases (v.world 0)
    (Fin.cases (v.world 1)
    (Fin.cases (v.world 2)
    (Fin.cases (v.world 3)
    (Fin.cases (v.world 4)
    (Fin.cases (v.world 5)
    (Fin.cases (v.owner)
    (Fin.cases (v.source)
    (Fin.cases (v.payload)
    (Fin.cases (v.proofTree)
    (Fin.cases (v.receiver)
    (Fin.cases (ht)
    (Fin.cases (ha)
    (Fin.cases (hb)
    (fun j => Fin.elim0 j)))))))))))))) i

def tail (x : Term n) := unary .rightCode (unary .pred x)
def first (x : Term n) := unary .leftCode (tail x)
def second (x : Term n) := unary .rightCode (tail x)

def tailOk (h : Proof Δ (expression w x)) : Proof Δ (expression w (tail x)) :=
  appOne .rightCode (appOne .pred h)

def firstOk (h : Proof Δ (expression w x)) : Proof Δ (expression w (first x)) :=
  appOne .leftCode (tailOk h)

def secondOk (h : Proof Δ (expression w x)) : Proof Δ (expression w (second x)) :=
  appOne .rightCode (tailOk h)

def Valid.left (v : Valid Δ w r u f x c z) : Valid Δ w r u (first f) (first x) (first c) z :=
  ⟨v.world,v.owner,firstOk v.source,firstOk v.payload,firstOk v.proofTree,v.receiver⟩

def Valid.right (v : Valid Δ w r u f x c z) : Valid Δ w r u (second f) (second x) (second c) z :=
  ⟨v.world,v.owner,secondOk v.source,secondOk v.payload,secondOk v.proofTree,v.receiver⟩

def Valid.opened (v : Valid Δ w r u f x c z) :
    Valid Δ w r (Matching.extend u (first x)) (tail f) (second x) (first c)
      (Matching.extend z (first x)) :=
  ⟨v.world,Matching.extendedOk v.owner (firstOk v.payload),tailOk v.source,
    secondOk v.payload,firstOk v.proofTree,Matching.extendedOk v.receiver (firstOk v.payload)⟩

def entry (k : Nat) (r : Fin 6 → Term n) (u f x c z t : Term n) :=
  Pattern.form (direct (args r u f x c z t t t)) (Laws.input k)

structure Ready (Δ : List (Formula n)) (w g : Term n) (k : Nat) (r : Fin 6 → Term n)
    (u f x c z a : Term n) extends Valid Δ w r u f x c z where
  ctx : Proof Δ (envOk w g)
  found : Row Δ w g (entry k r u f x c z (value a))

end Descent
end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Operand.Closure.Archive