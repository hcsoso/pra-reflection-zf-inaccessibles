import TimeTravelZF.CertificateSessionSeedPaths

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.SeedSymbols
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open PathCode
open TreeScan.Travel.Agreement hiding project
open TreeScan.Travel.Inputs.Test (termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {n m : Nat} {Δ : List (Formula n)} {x y z f w e : Term n}
set_option maxHeartbeats 650000


open Inaccessible.Induction.Transfer (Book transferBooks)
set_option maxRecDepth 12000

def pass (h : Proof Δ (symbolOk (.numeral 3) x)) :
    Proof Δ (symbolOk (.numeral 2) (ScannerCode.pass x)) :=
  branch (fixedSymbol _) (fixedSymbol _) (callThree h (fixedSymbol _) (fixedSymbol _) (fixedSymbol _))

def scan (h : Proof Δ (symbolOk (.numeral 3) x)) :
    Proof Δ (symbolOk .one (ScannerCode.scan x)) :=
  callTwo (pass h) (fixedSymbol (.proj (n := 1) 0))
    (Parameter.recOk (fixedSymbol (.zero 0))
      (callTwo (fixedSymbol .nodeCode) (fixedSymbol (.proj (n := 2) 1)) (pass h)))

def old (h : Proof Δ (symbolOk (.numeral 3) x)) :
    Proof Δ (symbolOk (.numeral 3) (ScannerCode.old x)) :=
  callOne (scan h) (fixedSymbol (.proj (n := 3) 0))

def shared (h : Proof Δ (symbolOk (.numeral 3) x)) (a : Proof Δ (symbolOk (.numeral 2) y)) :
    Proof Δ (symbolOk (.numeral 3) (ScannerCode.shared x y)) :=
  either (old (either (old h) (fixedSymbol _))) (table a)

def closed (b : Proof Δ (symbolOk (.numeral 2) x)) (a : Proof Δ (symbolOk (.numeral 2) y)) :
    Proof Δ (symbolOk (.numeral 3) (ScannerCode.closed x y)) := by
  have z := fixedSymbol (Δ := Δ) (.zero 3)
  have o := fixedSymbol (Δ := Δ) (constNat 3 1)
  have c := fixedSymbol (Δ := Δ) TreeScan.contextP
  have f := callTwo b z z
  have p := fixedSymbol (Δ := Δ) Program.pairCode
  have node := fixedSymbol (Δ := Δ) Program.nodeCode
  have op := callTwo node o (callTwo node f z)
  exact guard (fixedSymbol TreeScan.current)
    (callTwo node (callTwo p o (callTwo p op c)) (callTwo p (start a) z))
    (callTwo (fixedSymbol _) c f)

def books (h : Proof Δ (symbolOk (.numeral 3) x)) (bs : List Book) :
    Proof Δ (symbolOk (.numeral 3) (ScannerCode.includeBooks x bs)) := by
  match bs with
  | [] => exact h
  | b :: bs => exact either (fixedSymbol (TreeScan.ClosedUse.rule b.closed)) (books h bs)

def basics (h : Proof Δ (symbolOk (.numeral 3) x)) :
    Proof Δ (symbolOk (.numeral 3) (ScannerCode.basics x)) :=
  either (fixedSymbol TreeScan.witnessRule) (either (fixedSymbol TreeScan.unpackRule)
    (either (fixedSymbol (TreeScan.Keep.rule 2)) h))

def literals (h : Proof Δ (symbolOk (.numeral 3) x)) :
    Proof Δ (symbolOk (.numeral 3) (ScannerCode.literals x)) :=
  either (fixedSymbol _) (either (fixedSymbol TreeScan.Inst.rule) (either (fixedSymbol TreeScan.splitRule)
    (either (fixedSymbol TreeScan.cutRule) (either (fixedSymbol TreeScan.clashRule) h))))

def scanner (h : Proof Δ (symbolOk (.numeral 3) x)) :
    Proof Δ (symbolOk (.numeral 3) (ScannerCode.scanner x)) :=
  books (literals (basics h)) transferBooks

def controller {Γ : List (Formula 2)} (u menu : Term 2)
    (address : Proof Γ (symbolOk (.numeral 2) (OpenCode.assemble u)))
    (bad : Proof Γ (symbolOk (.numeral 2) (.binary BookCode.bad (.var 0) (.var 1))))
    (rules : Proof Γ (symbolOk (.numeral 3) menu)) :
    Proof Γ (symbolOk (.numeral 3) (ScannerCode.controller u menu)) :=
  shared (scanner (either (closed bad address) rules)) address

end TimeTravelZF.Arithmetic.Certificate.SeedSymbols
