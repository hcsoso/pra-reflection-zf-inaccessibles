import TimeTravelZF.CertificatePathSymbols

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.PathCode
open Program Stopping Coding PRLogic
open Aux Aux.Replay Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Lowering
open Inaccessible.Induction.Transfer
open TreeScan.Library (paths follow stepP)

open Pattern (eval consEval numeralEval)
open Scan (cons)
open TreeScan.Travel.Inputs
open GateCode (app threeArgs threeArgsEq)
variable {n m : Nat} {ρ : Fin n → Nat} {x y z : Term n} {a b c : Program m}

def travel := Lists.fold (.proj 0) (Test.term (turn (.var 0) (.var 1)))

theorem walk (bs : List Bool) (p : Program 3) :
    travel.eval (two (listCode Bool.toNat bs) (program p)) =
      program (bs.foldr stepP p) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    unfold travel at *
    rw [listCode_cons,Lists.fold_cons,ih,List.foldr_cons]
    exact turnEq (ρ := three b.toNat (program (bs.foldr stepP p)) (program p))
      (d := b) (p := bs.foldr stepP p) (y := .var 0) (x := .var 1) rfl rfl

theorem backwards (bs : List Bool) (p : Program 3) :
    bs.reverse.foldr stepP p = follow bs p := by
  induction bs generalizing p with
  | nil => rfl
  | cons b bs ih => rw [List.reverse_cons,List.foldr_append,follow]; exact ih _

theorem travelEq (bs : List Bool) (p : Program 3) :
    travel.eval (two (path bs) (program p)) = program (follow bs p) := by
  rw [path,walk,backwards]

def offer : Term 3 :=
  guard 3 (.numeral (program TreeScan.current)) (.binary travel (.var 0) (.var 2))
    (.numeral (program (constNat 3 1)))

def index := Lists.fold (Test.term (.numeral (program (.zero 3))))
  (Test.term (either 3 offer (.var 1)))

def base (b : Book) :=
  lowerCode.apply₁ (TreeScan.ClosedUse.constant (Source.Quote.addr b.closed.proof [b.bad]))

theorem offerEq (b : Book) (e : List Bool) (r : Nat) :
    eval (three (path e) r (program (base b))) offer = program (Volume.matchP b e) := by
  apply guardEq (numeralEval _ _) _ (numeralEval _ _)
  rw [TupleCode.binaryEval]
  exact travelEq e (base b)

theorem indexEq (b : Book) (es : List (List Bool)) :
    index.eval (two (listCode path es) (program (base b))) = program (Volume.lookup b es) := by
  unfold index
  induction es with
  | nil =>
    rw [listCode_nil,Lists.fold_nil,Volume.lookup]
    exact numeralEval (Descend.single (program (base b))) (program (.zero 3))
  | cons e es ih =>
    rw [listCode_cons,Lists.fold_cons,ih,Volume.lookup]
    exact eitherEq (offerEq b e (program (Volume.lookup b es))) (y := .var 1)
      (b := Volume.lookup b es) rfl

def table (x : Term n) := Term.binary index (.unary enumerate x) (start x)

theorem tableEq (b : Book)
    (h : eval ρ x = program (Source.Quote.addr b.closed.proof [b.bad])) :
    eval ρ (table x) = program (Volume.lookup b (Volume.entries b)) := by
  rw [table,TupleCode.binaryEval,startEq h,GroupCode.unaryEval,h,TupleCode.call,enumerateEq]
  exact indexEq b _

end TimeTravelZF.Arithmetic.Certificate.PathCode