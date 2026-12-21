import TimeTravelZF.CertificateRouteMerge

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

/-- The parameter e supplies the common context, argument and initial index.
The branch program receives the entry, its occurrence index and e. -/
structure Plan where
  language : HistoryInduction.Language
  trial : Bool
  claim : Program 1
  branch : Program 3
  base : Program 1
  context : Program 1
  argument : Program 1
  start : Program 1

namespace Plan
variable (P : Plan)

def W (e : Term n) := width P.trial (.unary P.base e)
def G (e : Term n) := Term.unary P.context e
def T (e : Term n) := Term.unary P.argument e
def seed (e : Term n) := Term.unary P.start e
def cursor (x e : Term n) := Term.binary (fold keyCode P.claim) x (P.seed e)
def goal (x e : Term n) := lookup P.trial P.claim (P.T e) x (P.seed e)
def item (x u e : Term n) := atAddress P.trial (P.T e) (clause P.claim x u)
def branchCode (x u e : Term n) := Term.ternary P.branch x (index u) e

def valid (x u e : Term n) :=
  (rules P.language).ok (P.branchCode x u e) (P.W e) (P.G e) (Assembly.neg (P.item x u e))

def proofAt (s : Term n) := head (rest s)
def flagAt (s : Term n) := rest (rest s)
def pack (u r b : Term n) := cons u (cons r b)

def readCursor (u r b : Term n) : Proof Δ (.eq (head (pack u r b)) u) :=
  pairFields.tailNode _ _

def readProof (u r b : Term n) : Proof Δ (.eq (proofAt (pack u r b)) r) :=
  (mapOne tailP (pairFields.headNode u (cons r b))).eqTrans (pairFields.tailNode _ _)

def readFlag (u r b : Term n) : Proof Δ (.eq (flagAt (pack u r b)) b) :=
  (mapOne headP (pairFields.headNode u (cons r b))).eqTrans (pairFields.headNode _ _)

def accept (x s e : Term n) := Formula.conj (.eq (flagAt s) .one) (P.valid x (head s) e)
def acceptTest := TreeScan.Travel.Inputs.Test.code (P.accept (.var 0) (.var 1) (.var 2) : Formula 3)
def verdict (x s e : Term n) := Term.ternary P.acceptTest x s e

def initial (e : Term n) :=
  pack (P.cursor .zero e) (stopCode (P.W e) (P.G e)) .one

def update (x s e : Term n) :=
  let u := head s
  pack (.ternary (cell keyCode P.claim) x u (P.seed e))
    (merge (P.W e) (P.G e) (P.item x u e) (atAddress P.trial (P.T e) (rest u))
      (P.branchCode x u e) (proofAt s)) (P.verdict x s e)

def startCode := TreeScan.Travel.Inputs.Test.term (P.initial (.var (n := 1) 0))
def stepCode := TreeScan.Travel.Inputs.Test.term (P.update (.var (n := 3) 0) (.var 1) (.var 2))
def machine := Lists.fold P.startCode P.stepCode
def run (x e : Term n) := Term.binary P.machine x e
def output (x e : Term n) := proofAt (P.run x e)
def accepts (x e : Term n) := Formula.eq (flagAt (P.run x e)) .one
end Plan

end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode