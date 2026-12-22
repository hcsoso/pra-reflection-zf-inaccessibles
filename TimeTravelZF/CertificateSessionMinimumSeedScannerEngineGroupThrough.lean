import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineGroupMotion
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
open Program Stopping PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded
open ClaimCode.Path.ArithmeticRead (direct directValid)
open TreeScan.Travel.Agreement
open Script.Scan (nonzeroTerm liveEq)
open Template (Row pairMove)
open Transfer Aux Aux.Replay
open Safe
open ScannerCode (fixedP)
open RootCut (four)
set_option maxRecDepth 9000
set_option maxHeartbeats 90000
set_option pp.maxSteps 120
namespace Links
variable {Γ : List (Formula 2)} {W G X Y Z U A B C : Term 2}

open TreeScan Lowering

open PathFold.Packed
open PRA.Specialize
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {n m : Nat} {Δ : List (Formula n)} {w g a b c i d t p x y j : Term n}

open Carry (read wide number moveWide moveRead subRead subWide general exprPair wideEq)
open TreeScan.Travel.Inputs
open RootCut (four)
open Literal (terminalCheck)
variable {u l r : Term n}

open TupleCode (first rest stack run)
open GroupCode (rows down)
open Groups (state before backAt returning)
open Carry (exprMove equalFour)
variable {q : Term n}

open TreeScan.Travel.Inputs.Test (termEq)
variable {k : Nat}

def atZero (d b c : Term n) : Proof Δ (.eq (current d b c .zero) c) :=
  Sequence.headEq (Sequence.restEq (Sequence.restEq (Sequence.base GroupCode.down (Sequence.push d b c))))

def backZero (d b c t : Term n) : Proof Δ (.eq (first (backAt d b c t .zero)) t) :=
  Sequence.headEq (Sequence.base GroupCode.back (cons t (stack (state d b c d))))

def scanAll (v : feed true Δ g d b c) (h : Proof Δ (start g u d b c t p))
    (r : Row Δ (.unary .succ d) g (Carry.read u t (current d b c d))) :
    Row Δ (.unary .succ d) g (Carry.read u (first (backAt d b c t d)) c) := by
  let init := r.cast (moveRead (backZero d b c t).symmEq
    (moveCurrent (d := d) (b := b) (c := c) (subZero d).symmEq))
  exact (finish true v h init).cast (moveRead (.refl _) ((moveCurrent (diffSelf d)).eqTrans (atZero d b c)))


def widthAll (v : feed false Δ g d b c) (h : Proof Δ (start g u d b c t p))
    (r : Row Δ (.unary .succ d) g (wide t (number (.unary .succ d)))) :
    Row Δ (.unary .succ d) g (wide (first (backAt d b c t d)) (number (.unary .succ d))) :=
  finish false v h (r.cast (moveWide (backZero d b c t).symmEq (.refl _)))

def initial (env : Proof Δ (envOk (.unary .succ d) g))
    (ha : Proof Δ (expression (.unary .succ d) (.binary rows d b)))
    (hc : Proof Δ (expression (.unary .succ d) c)) :
    Row Δ (.unary .succ d) g (position d b (denied (.binary rows d b) c) .zero) :=
  (negative env ha hc).cast (moveHas (moveMinus (mapTwo rows (subZero d).symmEq (.refl b)))
    (atZero d b (denied (.binary rows d b) c)).symmEq)

def last (env : Proof Δ (envOk (.unary .succ d) g))
    (ready : Proof Δ (Sequence.prepared d b c))
    (base : Row Δ (.unary .succ d) g (position d b c .zero)) :
    Row Δ (.unary .succ d) g (has (minus b) (current d b c d)) := by
  have e := (recBase (Δ := Δ) b (.proj 0) (GroupCode.step GroupCode.argP GroupCode.joinP)).eqTrans
    (.equation (.proj 0 _))
  exact (positionAt env ready base (withinSelf d)).cast
    (moveHas (moveMinus ((mapTwo rows (diffSelf d) (.refl _)).eqTrans e)) (.refl _))

def logAt (k : Nat) := TupleCode.ctx (GroupCode.saved k)

structure Facts (k : Nat) (g : Term 2) where
  least : Row hypotheses width g (has GroupCode.least (logAt k))
  matrix : Row hypotheses width g (has GroupCode.matrix (logAt k))
  denial : Row hypotheses width g (has DenialCode.code (logAt k))
  pair : Row hypotheses width g (fits (GroupCode.join GroupCode.matrix DenialCode.code) (number width))
  target : Row hypotheses width g (fits GroupCode.target (number width))
  inputs : feed true hypotheses g (.var 0) GroupCode.core (GroupCode.start k)
  rows : feed false hypotheses g (.var 0) GroupCode.core (GroupCode.start k)

variable (env : Proof hypotheses (envOk width G)) (sym : Proof hypotheses (symbolOk (.numeral 3) U))
variable (facts : Facts k G)

include env in
def zeroAt (k : Nat) :
    Row hypotheses width G (position (.var 0) GroupCode.core (GroupCode.start k) .zero) :=
  initial env Groups.targetOk (Sequence.contextOk k)

include env sym in
def prepare (k : Nat) :
    Proof hypotheses (start G U (.var 0) GroupCode.core (GroupCode.start k) (GroupCode.endProof k)
      (zeroAt env k).code) :=
  .conjIntro env (.conjIntro sym (.conjIntro (Groups.preparedAt k)
    (.conjIntro (Groups.endOk k) (zeroAt env k).check)))

include env sym facts in
def readTree : Row hypotheses width G (Carry.read U (GroupCode.tree k) (GroupCode.start k)) :=
  scanAll facts.inputs (prepare env sym k)
    (endRead env sym (CodeValidity.leastOk width) (CodeValidity.matrixOk width) denialOk
      (Groups.contextOk k) facts.least facts.matrix facts.denial
      (last env (Groups.preparedAt k) (zeroAt env k)))

include env sym facts in
def boundTree : Row hypotheses width G (wide (GroupCode.tree k) (number width)) :=
  widthAll facts.rows (prepare env sym k)
    (endWide env (CodeValidity.leastOk width) (CodeValidity.matrixOk width) denialOk
      (Groups.contextOk k) (numeralOk width width) facts.pair)

include env sym facts in
def readCut (ok : Proof hypotheses (expression width X))
    (left : Row hypotheses width G (Carry.read U X (BookCode.entry k))) :
    Row hypotheses width G (Carry.read U (GroupCode.cut k X) (GroupCode.log k)) :=
  cutRead env sym Groups.targetOk (Sequence.contextOk k) ok (Groups.treeOk k) left
    (readTree env sym facts)

include env sym facts in
def boundCut (ok : Proof hypotheses (expression width X))
    (left : Row hypotheses width G (wide X (number width))) :
    Row hypotheses width G (wide (GroupCode.cut k X) (number width)) :=
  cutWide env Groups.targetOk (Sequence.contextOk k) ok (Groups.treeOk k) (numeralOk width width)
    facts.target left (boundTree env sym facts)

end Links
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
