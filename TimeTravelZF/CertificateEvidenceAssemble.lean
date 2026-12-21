import TimeTravelZF.CertificateEvidenceFields

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.AnswerCode.Route.Service.Packing
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Template (Row pairMove)
open TreeScan.Travel (drop)
open Script.Scan (nonzeroTerm)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {n : Nat} {Δ : List (Formula n)} {w g a b c t x y p l d e r : Term n}
variable {f : Program 1}
set_option maxHeartbeats 2000000


open Walk (Action raised raisedZero substVar)
open ClaimCode
open ClaimCode.Matching (numbers linksAt)
open ClaimCode.Path.ArithmeticRead.Logic.Machine (truth)
open Maximal (existsCode)
variable {z i : Term n}

open ClaimCode.Operand.Closure.Archive.Descent (agreesAt)
open SourceProgram (value)
open ClaimCode.Path.ArithmeticRead.Logic.Machine.Denied (Challenge arity)

def assemble (ctx : Proof Δ (envOk w g)) (ok : Proof Δ (well w (bundle t z y a)))
    (link : Row Δ w g (Assembly.conj (atField t z y (compat a))
      (atField t z y (Service.agrees a))))
    (matching : Row Δ w g (linksAt (numbers z) y (arity a)))
    (denied : Row Δ w g (Assembly.neg (truth a y))) :
    Row Δ w g (bundle t z y a) := by
  have l := insidePair ok
  have m := insidePair l.conjRight
  have r := insidePair m.conjRight
  have tail := pairRow ctx r.conjLeft r.conjRight matching.check denied.check
  have mid := pairRow ctx m.conjLeft m.conjRight (link.right ctx m.conjLeft).check tail
  exact ⟨_,pairRow ctx l.conjLeft l.conjRight (link.left ctx l.conjLeft).check mid⟩

def produce (ht : Proof Δ (expression w t))
    (c : Challenge Δ w g z y (arity a) a)
    (link : Row Δ w g (agreesAt t z (value a))) :
    Row Δ w g (instanceOf (.unary generator a) t) := by
  have ok := evidenceOk (w := w) false ht a
  have mid := insideExists (Translation.moveWell (takeBoth z _).symmEq
    (Instancing.preserves (exOk ok) c.frame))
  have eq := bundleEq c.frame t y a
  have data := assemble c.ctx (Translation.moveWell eq.symmEq (Instancing.preserves mid c.tuple))
    (link.cast (compareEq ht c.frame y a).symmEq) c.matching c.denied
  exact (pack c.ctx c.frame c.tuple ok (data.cast eq.symmEq)).cast (peel false t a).symmEq

end TimeTravelZF.Arithmetic.Certificate.AnswerCode.Route.Service.Packing
