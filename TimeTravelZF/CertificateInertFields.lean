import TimeTravelZF.CertificateWitnessOpen
import TimeTravelZF.CertificateMatchingChecked
import TimeTravelZF.CertificateInertSyntax

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.AnswerCode
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Template (Row HistoryRow pairMove)
open Walk (Action)
variable {n : Nat} {Δ : List (Formula n)} {w g a b t x y p : Term n}
variable {L : HistoryInduction.Language} {f : Program 1}
set_option maxHeartbeats 2000000

namespace Route

open TreeScan.Travel.Inputs (Test.termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs.Test (correct)
variable {s e u r : Term n}

namespace Service
open Maximal (existsCode)
open Template (Ambient)
open Indexed (X W fetch scan)
open Lifting (ensure open2 open5 ltL ltR)
variable {d k : Term n} {trial : Bool}



open ClaimCode.Path.ArithmeticRead.Logic.Machine (truth)
open Compiler.Layout (localInputs)

def untouched (trial : Bool) (t : Term n) (two : Proof Δ (well (.numeral 2) x))
    (three : Proof Δ (well (.numeral 3) x)) :
    Proof Δ (.eq (opened trial t (.numeral 2) x) x) := by
  cases trial
  · exact Inert.fixedForm (.inst t) two
  · exact (openMove t (.numeral 2) (Inert.fixedForm .shift three)).eqTrans
      (Inert.fixedForm (.inst t) two)

def unpackTests (trial : Bool) (t x : Term n) :
    Proof Δ (.eq (opened trial t (.numeral 2) (tests x))
      (.unary ClaimCode.linkP (.unary Uniform.arityP x))) := by
  have e := unaryComp (Δ := Δ) ClaimCode.linkP Uniform.arityP (Fin.cases x Fin.elim0)
    (Proof.refl (.unary Uniform.arityP x))
  have h := Translation.moveWell e (ClaimCode.PairScope.linksOk .zero _)
  exact (untouched trial t h (ClaimCode.checksOk .zero x)).eqTrans e

def unpackDenial (trial : Bool) (t x : Term n) :
    Proof Δ (.eq (opened trial t (.numeral 2) (denial x))
      (Assembly.neg (truth x Recover.fresh))) :=
  (untouched trial t (negOk (ClaimCode.truthOk .one x))
    (negOk (ClaimCode.truthOk (.numeral 2) x))).eqTrans
      (pairMove 3 (Inert.self (ClaimCode.truthOk .zero x)).symmEq (.refl bottom))

namespace Site
variable {B : Compiler.Layout} (S : Site B)

def links : S.fact (.unary ClaimCode.linkP (.unary Uniform.arityP body)) :=
  S.fields.matching.cast (unpackTests B.trial (T B) body)

def readSlot {i : Term 2}
    (lt : Proof localInputs (lower (.unary Uniform.arityP body) (.unary .succ i))) :
    S.fact (ClaimCode.Selection.entry i) :=
  ClaimCode.Selection.select (w := W B) (S.inside.valid 0) S.links lt

def tupleLinks : S.fact (ClaimCode.Matching.linksAt
    (.numeral ClaimCode.frameBase) Recover.fresh (.unary Uniform.arityP body)) :=
  S.links.cast (ClaimCode.Matching.tableAt _)

def tupleArgs (B : Compiler.Layout) : Proof localInputs
    (ClaimCode.Matching.args (layer B) (.numeral ClaimCode.frameBase) Recover.fresh) :=
  .conjIntro (ClaimCode.PairScope.frameOk (W B))
    (variableOk (withinPrev (ClaimCode.PairScope.room (W B))))

def refusal : S.fact (Assembly.neg (truth body Recover.fresh)) :=
  S.fields.denied.cast (unpackDenial B.trial (T B) body)

end Site
end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode