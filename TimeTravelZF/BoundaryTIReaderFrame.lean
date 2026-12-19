import TimeTravelZF.BoundaryTIReaderZero
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer.Reader
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Library TreeScan.Library.Partial
variable {n : Nat} {Δ : List (Formula n)}
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs
open Source.Quote (form)
open Library.Encode (val)
open TreeScan.Travel.Agreement
open Literal (rep stepPair successorBody)
open Aux.Rows (vacant represents)
variable {q : Program 3} {i d g r : Term n}

open Script.Counter.Evaluation.Conflict (recursor baseEq stepEq)

def follow (a : Term n) := joinCode 9 a (val (form (Rows.successor 1 0)))
def value (i : Term n) := recursor emptyCode (tagTerm 10 (follow (.var 1))) i
def frame (i : Term n) := deniedCtx (rep i 0) (push (value i) .zero)

def firstValue : Proof Δ (.eq (value .zero) emptyCode) := by
  have h := baseEq (Δ := Δ) emptyCode (tagTerm 10 (follow (.var 1)))
  simp only [emptyCode,val,Term.subst_binary,Term.subst_zero] at h
  exact h

def nextValue (i : Term n) : Proof Δ (.eq (value (.unary .succ i)) (tagTerm 10 (follow (value i)))) := by
  have h := stepEq (Δ := Δ) emptyCode (tagTerm 10 (follow (.var 1))) i
  simp only [follow,tagTerm,joinCode,val,Term.subst_binary,Term.subst_zero,numberSubst] at h
  exact h

def zeroTree : Term n :=
  let g := frame (n := n) .zero
  empty.insert g (baseChild (deniedCtx (ClosedUse.form empty.bad) g))

def zeroCheck (q : Program 3) (bound : Proof Δ (Internal.lower d .one)) :
    Proof Δ (Transfer.checked (scanner q) d zeroTree (frame .zero)) := by
  let g := frame (n := n) .zero
  have hit : Proof Δ (present g emptyCode) :=
    Literal.member firstValue (presentTail _ (presentHead _ _))
  have path : Includes (ClosedUse.rule empty.closed) (scanner q) :=
    position (Literal.steps (basic q)) transferBooks ⟨0,by decide⟩
  exact empty.cut path (rules q).cut
    (baseCheck q bound (presentHead _ _) (presentTail _ hit) (presentTail _ (presentHead _ _)))

def liftDenial (i : Term n) :
    Proof Δ (.eq (.unary Commute.targetLift (tagTerm 8 (rep i 0))) (tagTerm 8 (rep i 1))) := by
  have e := Literal.lift (Δ := Δ) i (represents (.var 0) 0).neg
  simp only [F.lift,F.rename,Rows.renameRep,Literal.formula] at e
  exact (mapOne Commute.targetLift (mapTwo .nodeCode (.refl (.numeral 8)) (Literal.plain i 0))).eqTrans
    (e.eqTrans (mapTwo .nodeCode (.refl (.numeral 8)) (Literal.plain i 1).symmEq))

def raised (i : Term n) := imageOf Commute.targetLift (frame (.unary .succ i))
def deniedNext (i : Term n) :
    Proof Δ (present (raised i) (tagTerm 8 (rep (.unary .succ i) 1))) := by
  have e := imageCons (Δ := Δ) Commute.targetLift (tagTerm 8 (rep (.unary .succ i) 0))
    (push (value (.unary .succ i)) .zero)
  exact memTransport e (liftDenial _).symmEq (presentHead _ _)

end TimeTravelZF.Inaccessible.Induction.Transfer.Reader
