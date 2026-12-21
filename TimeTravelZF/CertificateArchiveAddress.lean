import TimeTravelZF.CertificateArchiveReindex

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


open ClaimCode.Operand.Closure (linked)
open ClaimCode.Operand.Closure.Archive
open ClaimCode.Operand.Compare (same smaller)
open TreeScan.Travel.Inputs.Archive.Links (sourceF)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (frameOf)

variable {slot : Parameter.Slot 2} {S : Site B}

def Address.owner (a : S.Address slot) :=
  Pattern.expr (values a.value body 0) (frameOf (.var 0))
def Address.sourceFormula (a : S.Address slot) :=
  Pattern.expr (values a.value body 0) (sourceF (.var 0))

def Address.ownerValid (a : S.Address slot) :
    Proof localInputs (expression (layer B) a.owner) :=
  Pattern.exprProof _ (a.valid.valid 0) (frameOf (.var 0))

def Address.formulaValid (a : S.Address slot) :
    Proof localInputs (expression (layer B) a.sourceFormula) :=
  Pattern.exprProof _ (a.valid.valid 0) (sourceF (.var 0))

def Address.aligned (a : S.Address slot) :
    S.fact (linked a.owner a.sourceFormula (Walk.var 1) (SourceProgram.value body)) := by
  rw [linkedAt]
  exact S.fields.agreement.cast (readBindings B.trial a.agrees body ClaimCode.agrees)

def Address.record (a : S.Address slot) (x c : Term 2) :=
  Certified localInputs (layer B) (S.inside.tail 0) a.owner a.sourceFormula x c

def Address.certified (a : S.Address slot) {x c : Term 2}
    (hx : Proof localInputs (expression (layer B) x))
    (hc : Proof localInputs (expression (layer B) c))
    (hs : S.fact (header a.owner a.sourceFormula x c))
    (hd : S.fact (deep c)) : a.record x c :=
  ⟨a.ownerValid,a.formulaValid,hx,hc,hs,hd⟩

def Address.rejectSame (a : S.Address slot) {x c l r : Term 2}
    (eq : Proof localInputs (.eq body (same l r))) (h : a.record x c) : S.result :=
  rejectEquality (reindex S.challenge eq) h (reindexLink a.aligned eq)

def Address.rejectSmaller (a : S.Address slot) {x c l r : Term 2}
    (eq : Proof localInputs (.eq body (smaller l r))) (h : a.record x c) : S.result :=
  rejectInequality (reindex S.challenge eq) h (reindexLink a.aligned eq)

end Site
end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode