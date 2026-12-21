import TimeTravelZF.CertificateWitnessFresh

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y a b d i : Term n}

open TreeScan.Travel.Inputs.Archive.Links (compatible sourceF)
open TreeScan.Travel.Inputs.Archive.Links.Cert.Vault.Correspondence (agreement)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (frameOf)
open Pattern (index up)
open Inaccessible.Induction.NumericBridge (quoted)

open TreeScan.Travel (fst snd)
open Target (unaryEq binaryEq)


open TreeScan.Travel.Agreement hiding project
open Walk (Action)
variable {t z : Term n}

open Template (Row Ambient pairMove)
open Template.Standard (Admissible)
variable {σ : Pattern.Slots n 2}

open Recover (ref)
open TreeScan (incBound withinFromSub extendBound)

open Fusion (admissible lifted)
open Script.Scan (nonzeroTerm liveEq)

open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs
variable {g : Term n}

namespace ArithmeticRead
variable {m : Nat} {xs : Fin m → Term n} {p q u v : Term n}
open TupleSyntax (arithmetic bin)

namespace Logic
open Translation (split)
variable {e : Term n} {back : Bool}

open Maximal (existsCode)
open Assembly (row)

namespace Machine
open TreeScan.Travel (pair)
open Atomic (hd tl lhsAt rhsAt tag)
open Script.Scan (scopeValue)
open Bounds (inForm)
variable {r s k : Term n}

open ArityProgram (formulaArity)
open Script.Scan (needLive)

namespace Eigen
open Recover (fresh)
open Descent (room)

def localTuple (y : Term n) := packed fresh (up y)
def freshOk (w : Term n) : Proof Δ (expression (.unary .succ w) fresh) :=
  variableOk (incBound (withinFromSub (zeroSub w)))

def localTupleOk (h : Proof Δ (expression w y)) :
    Proof Δ (expression (.unary .succ w) (localTuple y)) :=
  appTwo .pairCode (freshOk _) (Instancing.shiftOk h)

def extendTruth (ctx : Proof Δ (envOk (.unary .succ w) g))
    (h : Proof Δ (expression w y)) (ok : Proof Δ (inForm i a)) :
    Proof Δ (transfer (.unary .succ w) g (body a y) (truth a (localTuple y))
      (Machine.emit true (.unary .succ w) g .zero fresh (up y) a i)) :=
  retarget (openFresh h ok).symmEq (.refl _) (toPacked ctx (freshOk w) (Instancing.shiftOk h) ok)

def recoverTruth (ctx : Proof Δ (envOk (.unary .succ w) g))
    (h : Proof Δ (expression w y)) (ok : Proof Δ (inForm i a)) :
    Proof Δ (transfer (.unary .succ w) g (truth a (localTuple y)) (body a y)
      (Machine.emit false (.unary .succ w) g .zero fresh (up y) a i)) :=
  retarget (.refl _) (openFresh h ok).symmEq (fromPacked ctx (freshOk w) (Instancing.shiftOk h) ok)

def insideCtx (g a y : Term n) := cons (body a y) (outerCtx g)

def insideValid (ctx : Proof Δ (envOk w g)) (h : Proof Δ (expression w y))
    (ok : Proof Δ (inForm i a)) :
    Proof Δ (envOk (.unary .succ w) (insideCtx g a y)) :=
  extendEnv (bodyValid h ok) (shiftEnv ctx)

def fromPremise (ctx : Proof Δ (envOk w g)) (h : Proof Δ (expression w y))
    (ok : Proof Δ (inForm i a)) :
    Row Δ (.unary .succ w) (insideCtx g a y) (truth a (localTuple y)) := by
  have c := insideValid ctx h ok
  have z := extendTruth c h ok
  exact ⟨_,applyRow c z.conjRight.conjLeft z.conjRight.conjRight
    (premise (shiftEnv ctx) (bodyValid h ok))⟩

end Eigen

end Machine

end Logic

end ArithmeticRead

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path