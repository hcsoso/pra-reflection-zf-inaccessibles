import TimeTravelZF.CertificateDenialBranches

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


namespace Site
open ClaimCode.Path.ArithmeticRead.Logic.Machine.Denied
variable {B : Compiler.Layout} (S : Site B)

def frameLiteral :
    Proof localInputs (.eq (.numeral ClaimCode.frameBase) (ClaimCode.Matching.numbers (Walk.var 1))) :=
  AnswerCode.exprEq (TreeScan.Env.nums (.var (n := 2) 1))

def challenge :
    Challenge localInputs (layer B) (S.inside.tail 0) (Walk.var 1) Recover.fresh (arity body) body where
  ctx := S.inside.valid 0
  frame := variableOk (ClaimCode.PairScope.room (W B))
  tuple := (tupleArgs B).conjRight
  scope := exactWidth localData.conjRight.conjRight.conjLeft
  matching := S.tupleLinks.cast (mapThree ClaimCode.Matching.tableCode (.refl _) frameLiteral (.refl _))
  denied := S.refusal

end Site
end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode