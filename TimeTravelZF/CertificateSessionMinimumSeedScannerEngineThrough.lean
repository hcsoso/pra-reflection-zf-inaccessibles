import TimeTravelZF.CertificateSessionMinimumSeedNumberMigrationQuoteExpose
import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineRewind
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
namespace Carry
variable {Γ : List (Formula 2)} {W G X Y Z U A B C : Term 2}

open TreeScan Lowering

open PathFold.Packed
open PRA.Specialize
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {n m : Nat} {Δ : List (Formula n)} {w g a b c i d t p x y j : Term n}

open TupleCode (first rest blocks run down stack)
open Sequence (state before backAt returning)
variable {u : Term n}

def atZero (d b c : Term n) : Proof Δ (.eq (current d b c .zero) c) :=
  Sequence.headEq (Sequence.restEq (Sequence.restEq (Sequence.base TupleCode.down (Sequence.push d b c))))

def backZero (d b c t : Term n) : Proof Δ (.eq (first (backAt d b c t .zero)) t) :=
  Sequence.headEq (Sequence.base TupleCode.back (cons t (stack (state d b c d))))

def scanAll (h : Proof Δ (start g u d b c t p))
    (r : Row Δ (.unary .succ d) g (read u t (current d b c d))) :
    Row Δ (.unary .succ d) g (read u (first (backAt d b c t d)) c) := by
  let init := r.cast (moveRead (backZero d b c t).symmEq
    (moveCurrent (d := d) (b := b) (c := c) (subZero d).symmEq))
  exact (finish true h init).cast (moveRead (.refl _) ((moveCurrent (diffSelf d)).eqTrans (atZero d b c)))

def widthAll (h : Proof Δ (start g u d b c t p))
    (r : Row Δ (.unary .succ d) g (wide t (number (.unary .succ d)))) :
    Row Δ (.unary .succ d) g (wide (first (backAt d b c t d)) (Bundle.one n)) := by
  let init := r.cast (moveWide (backZero d b c t).symmEq (mapOne Target.numerals
    (mapOne .succ (subZero d).symmEq)))
  exact (finish false h init).cast (moveWide (.refl _)
    ((mapOne Target.numerals (mapOne .succ (diffSelf d))).eqTrans numberOne))

open SeedInput

def entryMember (env : Proof Δ (envOk w g))
    (ha : Proof Δ (expression w a)) (hb : Proof Δ (expression w b))
    (hc : Proof Δ (expression w c)) :
    Row Δ w g (member b (Pattern.expr (four a b c c)
      (Tuple.context (rendered (.var 0)) (rendered (.var 1)) (.var 2)))) := by
  let v := four a b c c
  have ok : ∀ j, Proof Δ (expression w (v j)) :=
    Fin.cases ha (Fin.cases hb (Fin.cases hc (Fin.cases hc (fun j => Fin.elim0 j))))
  let x := Tuple.context (rendered (.var (n := 4) 0)) (rendered (.var 1)) (.var 2)
  have h : Proof [] (present x (rendered (.var 1))) := presentTail _ (presentHead _ _)
  exact (congrArg (Row Δ w g) (memberEq v (.var 1) x)).mpr
    (Template.Standard.applyFixed (directValid ok) (ClaimCode.Path.fromEnv env) h)

def rootSlot (k : Nat) (env : Proof hypotheses (envOk width G)) :
    Row hypotheses width G (position (.var 0) MatrixCode.bodyTerm (TupleCode.initial k) .zero) := by
  let σ := Scan.slots (.var (n := 2) 0) (.var 1)
  have e := binaryComp blocks (.proj 0) MatrixCode.body σ (Δ := hypotheses) (.equation (.proj 0 σ)) (.refl _)
  exact (entryMember env (Matrix.omegaOk width) Matrix.argsOk (Sequence.entryOk k)).cast (moveMember (e.eqTrans (mapTwo blocks (subZero _).symmEq (.refl _)))
    (atZero (.var 0) MatrixCode.bodyTerm (TupleCode.initial k)).symmEq)

def beginScript (k : Nat) (env : Proof hypotheses (envOk width G))
    (sym : Proof hypotheses (symbolOk (.numeral 3) U)) (ok : Proof hypotheses (expression width X)) :
    Proof hypotheses (start G U (.var 0) MatrixCode.bodyTerm (TupleCode.initial k) X (rootSlot k env).code) :=
  .conjIntro env (.conjIntro sym (.conjIntro (Sequence.preparedAt k) (.conjIntro ok (rootSlot k env).check)))

def throughTuple (E : Engines) (k : Nat) (u : Term 2) (env : Proof hypotheses (envOk width G))
    (ok : Proof hypotheses (expression width (Unary.branch k u)))
    (scan : Row hypotheses width G (read (E.arm k u) (Unary.branch k u) (GroupCode.log k)))
    (bound : Row hypotheses width G (wide (Unary.branch k u) (number width))) :
    Unary.Continuation E k u G := by
  let h := beginScript k env (E.armValid k u) ok
  exact ⟨ok,expose k env,scanAll h scan,(congrArg (Row hypotheses width G)
    (oneEq (TupleCode.resume k (Unary.branch k u)))).mp (widthAll h bound)⟩

end Carry
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
