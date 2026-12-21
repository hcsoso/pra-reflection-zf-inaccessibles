import TimeTravelZF.CertificateRouteSite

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
open TreeScan.Travel.Agreement hiding project
open Indexed (X W fetch scan)
open Lifting (ensure open2 open5 ltL ltR)
variable {d k : Term n} {trial : Bool}


open Compiler.Layout (localInputs)
namespace Site
variable {B : Compiler.Layout} (S : Site B)

def layer (B : Compiler.Layout) := Term.unary .succ (.unary .succ (W B))
def field (B : Compiler.Layout) (x : Term 2) := opened B.trial (T B) (.numeral 2) x
def fact (x : Term 2) := Row localInputs (layer B) (S.inside.tail 0) x
def dataOk (S : Site B) : Proof localInputs (well (layer B) (evidence B.trial (T B) body)) :=
  evidenceOk B.trial S.argument body

def dataRow : S.fact (evidence B.trial (T B) body) := by
  let H := S.space.push (andOk S.keyOk (atAddressOk B.trial S.argument (ClaimCode.safe _ body)))
  let J := underBody H (exOk S.dataOk)
  exact ⟨_,Assembly.premise (J.outer.valid 0) S.dataOk⟩

structure Fields (S : Site B) where
  compatible : S.fact (field B (compat body))
  agreement : S.fact (field B (agrees body))
  matching : S.fact (field B (tests body))
  denied : S.fact (field B (denial body))

def fields : Fields S := by
  have ctx := S.inside.valid 0
  have first := insidePair S.dataOk
  have second := insidePair first.conjRight
  have third := insidePair second.conjRight
  let r := Row.right ctx first.conjRight S.dataRow
  let s := Row.right ctx second.conjRight r
  exact ⟨Row.left ctx first.conjLeft S.dataRow, Row.left ctx second.conjLeft r,
    Row.left ctx third.conjLeft s, Row.right ctx third.conjRight s⟩

end Site

end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode