import TimeTravelZF.BoundaryTIReaderFrame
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

def lifted (i : Term n) := push (follow (value i)) (raised i)
def opened (i : Term n) :=
  push (value i) (push (val (form (Rows.successor 1 0))) (lifted i))

def leftTree (i : Term n) :=
  Term.ternary (Literal.foldStep transferBooks) i (push (rep i 0) (opened i)) .zero

def rightTree (i r : Term n) :=
  unaryCell 1 (frame i) (deniedCtx (rep i 0) (opened i)) r

def branch (i r : Term n) :=
  cutCell (rep i 0) (opened i) (leftTree i) (rightTree i r)

def grow (i r : Term n) :=
  unaryCell 6 (follow (value i)) (frame (.unary .succ i))
    (unaryCell 3 (.binary .pairCode (value i) (val (form (Rows.successor 1 0))))
      (lifted i) (branch i r))

def left (q : Program 3) (i : Term n) (bound : Proof Δ (Internal.lower d .one)) :
    Proof Δ (Transfer.checked (scanner q) (.unary .succ d) (leftTree i)
      (push (rep i 0) (opened i))) :=
  Literal.advanceAll transferBooks ⟨2,by decide⟩ rfl (basic q) (incBound bound)
    (presentHead _ _) (presentTail _ (presentTail _ (presentHead _ _)))
    (presentTail _ (presentTail _ (presentTail _ (presentTail _ (deniedNext i)))))

def right (q : Program 3) (old : Proof Δ (Transfer.checked (scanner q) d r (frame i))) :
    Proof Δ (Transfer.checked (scanner q) d (rightTree i r) (deniedCtx (rep i 0) (opened i))) :=
  .conjIntro (Keep.intro (basePath (q := q) (.second (.second (.first .here))))
    (Keep.cons (presentHead _ _) (Keep.cons (m := 0) (presentTail _ (presentHead _ _)) (.refl _)))
    (.conjLeft old)) (WidthScan.keep (.conjRight old))

def repFit (i : Term n) (bound : Proof Δ (Internal.lower d .one)) :
    Proof Δ (ObjectWalk.DiagonalRead.accepts d (rep i 0)) := by
  have fit := Literal.width i (represents (.var 0) 0) (by decide : _ ≤ 1) bound
  have e := (Literal.plain (Δ := Δ) i 0).eqTrans (Literal.compile _ i).symmEq
  exact (mapTwo ObjectWalk.DiagonalRead.widthTest (.refl d) e).eqTrans fit

def combine (q : Program 3) (bound : Proof Δ (Internal.lower d .one))
    (old : Proof Δ (Transfer.checked (scanner q) (.unary .succ d) r (frame i))) :
    Proof Δ (Transfer.checked (scanner q) (.unary .succ d) (branch i r) (opened i)) := by
  have l := left q i bound
  have h := right q old
  exact .conjIntro (TreeScan.cut (rules q).cut (.conjLeft l) (.conjLeft h))
    (WidthScan.cut (repFit i (incBound (fitOfGap (zeroAdd d)))) (.conjRight l) (.conjRight h))

def step (q : Program 3) (bound : Proof Δ (Internal.lower d .one))
    (old : Proof Δ (Transfer.checked (scanner q) (.unary .succ d) r (frame i))) :
    Proof Δ (Transfer.checked (scanner q) d (grow i r) (frame (.unary .succ i))) := by
  have h := combine q bound old
  have hit : Proof Δ (present (frame (.unary .succ i)) (tagTerm 10 (follow (value i)))) :=
    Literal.member (nextValue _) (presentTail _ (presentHead _ _))
  exact .conjIntro (witnessIntro (basePath (.first .here)) hit
    (unpackIntro (basePath (.second (.first .here))) (presentHead _ _) (.conjLeft h)))
    (WidthScan.witness (WidthScan.unpack (.conjRight h)))

end TimeTravelZF.Inaccessible.Induction.Transfer.Reader
