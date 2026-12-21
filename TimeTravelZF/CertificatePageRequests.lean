import TimeTravelZF.CertificatePageRequest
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

open Path.ArithmeticRead.Logic.Machine (truthValid truthAnd)
open Path.ArithmeticRead.Logic.Machine.Denied (Challenge pairLaw)
open Template (HistoryRow pairMove)
open Translation (split)
open Bounds (inForm)
open Matching (linksAt numbers)
variable {i y : Term n} {L : HistoryInduction.Language}



open Admission.Verify.Issue (covers coversOk underPair underBinder reserveChild)
open AnswerCode.Route.Plan (catalogue)
open AnswerCode.Route.Enumeration (descend extent)
variable {Ξ : List (Formula 2)} {base C page pos src levelWidth : Term 2}


variable {w g u f x c z y i a b : Term 2} {r : Fin 6 → Term 2}


namespace Request

def left (q : Request Ξ w g C page src pos k r u f x c z y i (split (.numeral 2) a b)) :
    Request Ξ w (extended k r g C page u f x c z y i (split (.numeral 2) a b))
      C page src (descend pos) k r u (first f) (first x) (first c) z y i a :=
  ⟨q.start.denial.ctx,q.data.left,q.tuple,(Bounds.splitAt (Bounds.andArity a b) q.scope).conjLeft,
   q.paid,q.control,AnswerCode.Route.Enumeration.leftChild q.located⟩

def right (q : Request Ξ w g C page src pos k r u f x c z y i (split (.numeral 2) a b)) :
    Request Ξ w (extended k r g C page u f x c z y i (split (.numeral 2) a b))
      C page src (.binary .add (descend pos) (extent a)) k r u (second f) (second x) (second c) z y i b :=
  ⟨q.start.denial.ctx,q.data.right,q.tuple,(Bounds.splitAt (Bounds.andArity a b) q.scope).conjRight,
   q.paid,q.control,AnswerCode.Route.Enumeration.rightChild q.located⟩

def child (q : Request Ξ w g C page src pos k r u f x c z y i (cons (.numeral 3) a)) :
    Request Ξ w (extended k r g C page u f x c z y i (cons (.numeral 3) a))
      C page src (descend pos) k r (Matching.extend u (first x)) (tail f) (second x)
      (first c) (Matching.extend z (first x)) (Path.packed (first x) y) (.unary .succ i) a :=
  q.start.child.request

def binder (q : Request Ξ w g C page src pos k r u f x c z y i (cons (.numeral 3) a))
    (h : let base := extended k r g C page u f x c z y i (cons (.numeral 3) a)
         HistoryRow L Ξ w (extended k r base C page (Matching.extend u (first x)) (tail f)
           (second x) (first c) (Matching.extend z (first x)) (Path.packed (first x) y)
           (.unary .succ i) a) bottom) :
    HistoryRow L Ξ w (extended k r g C page u f x c z y i (cons (.numeral 3) a)) bottom :=
  q.start.child.resume h

end Request
end Descent
end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Operand.Closure.Archive