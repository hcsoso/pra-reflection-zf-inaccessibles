import TimeTravelZF.BoundaryTIReaderCut
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer.Tuple
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Library TreeScan.Library.Partial
variable {n : Nat} {Δ : List (Formula n)}
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs
open Source.Quote (form)
open Library.Encode (val)
open TreeScan.Travel.Agreement
open Literal (rep)
open Script.Counter (block bindRev packedRev matrixCode omegaCode targetEq)
open ZF.Bisimulation
open Arithmetic.Stopping
open Aux.Rows (leastInductive represents)
open Reader (scanner basePath)
variable {a b c z : Term n} {xs : List (Term n)}
variable {q : Program 3} {i d g r : Term n}

def context (a b g : Term n) :=
  push a (push b (push (joinCode 9 a b) (imageOf Commute.targetLift g)))

def openCell (a b g r : Term n) :=
  let both := joinCode 9 a b
  unaryCell 6 both g
    (unaryCell 3 (.binary .pairCode a b) (push both (imageOf Commute.targetLift g)) r)

def join (q : Program 3)
    (pos : Proof Δ (present g (tagTerm 10 (joinCode 9 a b))))
    (child : Proof Δ (Transfer.checked (scanner q) (.unary .succ d) r (context a b g))) :
    Proof Δ (Transfer.checked (scanner q) d (openCell a b g r) g) :=
  .conjIntro (witnessIntro (basePath (.first .here)) pos
    (unpackIntro (basePath (.second (.first .here))) (presentHead _ _) (.conjLeft child)))
    (WidthScan.witness (WidthScan.unpack (.conjRight child)))

def renderBlock (a b : Term n) :
    Proof Δ (.eq (rendered (block a b)) (tagTerm 10 (joinCode 9 (rendered a) (rendered b)))) :=
  (renderExists _).eqTrans (mapTwo .nodeCode (.refl _) (renderJoin a b))

def openBlock (q : Program 3) (pos : Proof Δ (present g (rendered (block a b))))
    (child : Proof Δ (Transfer.checked (scanner q) (.unary .succ d) r
      (context (rendered a) (rendered b) g))) :
    Proof Δ (Transfer.checked (scanner q) d (openCell (rendered a) (rendered b) g r) g) :=
  join q (Literal.member (renderBlock _ _) pos) child

def actual (i : Term n) := Script.Counter.Numerals.num i
def localCtx (i b g : Term n) := context (rendered (actual i)) (rendered b) g
def extendCtx (i b g : Term n) := push (rep i 0) (localCtx i b g)
def bind (i b g r : Term n) := openCell (rendered (actual i)) (rendered b) g
  (.ternary Reader.program i (localCtx i b g) r)

def single (q : Program 3) (pos : Proof Δ (present g (rendered (block (actual i) b))))
    (child : Proof Δ (Transfer.checked (scanner q) (.unary .succ d) r (extendCtx i b g))) :
    Proof Δ (Transfer.checked (scanner q) d (bind i b g r) g) :=
  openBlock q pos (Reader.cut q (incBound (fitOfGap (zeroAdd d))) (presentHead _ _) child)

def inheritAt {x y : Term n} (i b : Term n) (e : Proof Δ (.eq (.unary Commute.targetLift x) y))
    (h : Proof Δ (present g x)) : Proof Δ (present (extendCtx i b g) y) :=
  presentTail _ (presentTail _ (presentTail _ (presentTail _
    (Literal.member e (mapMember Commute.targetLift h)))))

def liftRep (i : Term n) (x : Nat) :
    Proof Δ (.eq (.unary Commute.targetLift (rep i x)) (rep i (x+1))) := by
  have e := Literal.lift (Δ := Δ) i (represents (.var 0) x)
  rw [Rows.liftRep] at e
  exact (mapOne Commute.targetLift (Literal.plain i x)).eqTrans
    (e.eqTrans (Literal.plain i (x+1)).symmEq)

def liftLeast (x : Nat) :
    Proof Δ (.eq (.unary Commute.targetLift (val (form (leastInductive x))))
      (val (form (leastInductive (x+1))))) := by
  have e := TreeScan.Witness.lifted (Δ := Δ)
    (Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Quoted.rename Encode.args
      (Separate.lifting 0) (leastInductive x))
  rw [Rows.renameLeast] at e
  exact e

end TimeTravelZF.Inaccessible.Induction.Transfer.Tuple
