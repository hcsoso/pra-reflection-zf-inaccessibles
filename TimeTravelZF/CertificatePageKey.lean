import TimeTravelZF.CertificatePageChildren

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Admission.Verify
open Program Stopping Coding PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open TreeScan.Travel.Inputs
open TreeScan.Travel.Funding (required)
open Archive.Links (sourceF)
open Parameter.Gates
open Template (Row)
variable {n : Nat} {Γ : List (Formula n)} {S : Slot 2}
variable {p q : Program 1} {t x y z : Term n}
set_option maxHeartbeats 1200000

open Template (pairMove)
open SourceProgram.Checked.AllowanceRead (call)
open SourceProgram.Checked.NumeralOrder (bound)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open ClaimCode.Path (fromEnv)
open Slot (compiled peak)
variable {Δ : List (Formula 2)} {a b c w g r u : Term 2}

open AnswerCode.Route.Compiler (permitted)
open SourceProgram.Checked.NumeralOrder (boundOk)
open SourceProgram.Checked.RankRead (grade charge)
open SourceProgram (value valueOk)
variable {i m f : Term 2}

open Inaccessible.Induction.NumericBridge.Tower (Site PairData)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Frame (fuel)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed.NumericalReply (issuedRow issuedKey)
namespace Issue
variable {k : Nat}

open AnswerCode.Route.Enumeration (position permittedAt)
open AnswerCode.Route.Plan (catalogue)
open AnswerCode.Route.Compiler.Layout (localInputs)
open AnswerCode.Route.Service (source ρ localData)
variable {σ : Fin 10 → Term 2} {d : Term 2}



open TreeScan (tagTerm joinCode replaceBound extendBound maxBounds)
open TreeScan.Travel.Denials (rank negRank pairRank binderRank)
open SourceProgram.Checked (normalized negRow exRow andRow)
open SourceProgram.Checked.RankRead (pairPremise pairPremiseEq)
open Script.Scan (needLive)
open ClaimCode.Operand (fourOk)
open Translation (split)
open ClaimCode.Matching (headArgs)
open AnswerCode.Route.Enumeration (descend)
variable {v : Term 2}

open AnswerCode.Route.Service (numeralStep)
open SourceProgram.Checked.AllowanceRead (target)

def offset : Nat → Term n → Term n
  | 0, t => t
  | j+1, t => .unary .succ (offset j t)

def offsetEq (j : Nat) (t : Term n) :
    Proof Γ (.eq (.binary .add (.numeral j) t) (offset j t)) := by
  induction j with
  | zero => exact zeroAdd t
  | succ j ih => exact (succAdd (.numeral j) t).eqTrans (mapOne .succ ih)

def keyLaw (k : Nat) : Proof (n := 10) []
    (.eq (Provenance.key (record k)) (offset 11 (.var 9))) :=
  (readKey k).eqTrans ((addSucc (.numeral 10) _).eqTrans (mapOne .succ (offsetEq 10 _)))

def keyAt (r : Term 2) := read r (Provenance.key (.var 0))

def offsetCode (j : Nat) (d : Term 2) (e : σ 9 = target d) :
    Proof Δ (.eq (Pattern.expr σ (offset j (.var 9))) (target (offset j d))) := by
  induction j with
  | zero =>
    rw [offset,offset]
    change Proof Δ (.eq (σ 9) (target d))
    rw [e]
    exact .refl _
  | succ j ih =>
    exact (ClaimCode.Path.unaryMove .succ ih).eqTrans (numeralStep _).symmEq

def keyRow (k : Nat) (ctx : Proof Δ (envOk w g)) (args : ∀ j, Proof Δ (expression w (σ j)))
    (e : σ 9 = target d) :
    Row Δ w g (equals (keyAt (entry k σ)) (target (issuedKey d))) := by
  let l := Template.Standard.applyFixed (directValid args) (fromEnv ctx) (keyLaw k)
  have q : Proof Δ (.eq (issuedKey d) (offset 11 d)) :=
    (addSucc (.numeral 10) _).eqTrans (mapOne .succ (offsetEq 10 _))
  have right := (offsetCode (Δ := Δ) 11 d e).eqTrans (mapOne Target.numerals q.symmEq)
  have keyExpr (t : Term 10) :
      Pattern.expr σ (Provenance.key t) = keyAt (Pattern.expr σ t) := by rfl
  refine Row.cast l (pairMove 1 ?_ right)
  rw [entry,← keyExpr]
  exact .refl _

end Issue

end TimeTravelZF.Arithmetic.Certificate.Admission.Verify
