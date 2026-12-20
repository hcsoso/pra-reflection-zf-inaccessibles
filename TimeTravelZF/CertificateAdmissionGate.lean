import TimeTravelZF.CertificateAdmissionLogic

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Admission
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open TreeScan.Travel.Inputs
open TreeScan.Travel.Funding (required)
open Archive.Links (sourceF)
open Pattern (eval numeralEval)
open JournalCode (lessOk selectOk twoOk)
open GateCode (less select lessEq selectEq)
variable {Δ : List (Formula 2)} {ρ : Fin 2 → Nat} {x y : Term 2} {a b : Program 1}

open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming combined → legacyGate
def limit : Term 2 := .binary Fuel.allowance (.var 0) (.var 1)
def amount : Term 1 := .unary .succ (required (sourceF (.var 0)))
def bounded := meetP (litP Frozen.arithmeticTest) (lowerP limit (litP (Test.term amount)))

def boundedOk : Proof Δ (symbolOk .one bounded) :=
  meetOk (fixedSymbol Frozen.arithmeticTest)
    (lowerOk (Fuel.allowanceOk _ _) (fixedSymbol (Test.term amount)))

theorem boundedEq (m : Nat) (A : Signed.Formula) :
    eval (two m A.code) bounded = program (Frozen.boundedTest A) :=
  meetEq (litEq _ Frozen.arithmeticTest)
    (lowerEq ((Layout.generic Fuel.allowance m A.code).trans (Fuel.allowanceEval m A))
      (litEq _ (Test.term amount)))

def extra (x : Term 2) := meetP (litP (Test.code (Frozen.late (.var 0))))
  (compareP (PathCode.unary x (litP (.proj 0))) (litP (Test.term .one)))
def extended (x : Term 2) := select 1 x x (extra bounded)

def extraOk (u : Proof Δ (symbolOk .one x)) : Proof Δ (symbolOk .one (extra x)) :=
  meetOk (fixedSymbol (Test.code (Frozen.late (.var 0))))
    (compareOk (Parameter.composition u
      (Fuel.consVector (fixedSymbol (.proj (n := 1) 0)) (Fuel.nilVector _)))
      (fixedSymbol (Test.term .one)))

def extendedOk (u : Proof Δ (symbolOk .one x)) : Proof Δ (symbolOk .one (extended x)) :=
  selectOk 1 u u (extraOk boundedOk)

theorem extraEq (u : eval ρ x = program a) :
    eval ρ (extra x) = program (Test.code (Frozen.added a (.var (n := 1) 0))) :=
  meetEq (litEq _ (Test.code (Frozen.late (.var 0))))
    (compareEq (PathCode.unaryEq u (litEq _ (.proj 0))) (litEq _ (Test.term .one)))

theorem extendedEq (m : Nat) (M : Transfer.Funded.Model) (k : Nat)
    (u : eval (two m M.sentence.code) x = program (legacyGate M k)) :
    eval (two m M.sentence.code) (extended x) = program (Frozen.admitted M k) :=
  selectEq u u (extraEq (boundedEq m M.sentence))

end TimeTravelZF.Arithmetic.Certificate.Admission
