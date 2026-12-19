import TimeTravelZF.BoundaryTISubstitution
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Denial
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script Script.Scan TreeScan
open TreeScan.Travel.Agreement Lowering
open Theory.Compile Theory.Compile.TowerReplay
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Thin
variable {k m n : Nat} {Δ : List (Formula n)} {a p : Term n}

/-- The checked proof has a conclusion. Retain its denial ahead of
the stored tower assumptions. -/
def compile : Nat → Program 2
  | 0 => proofTree 0
  | j+1 => proofCut j

def context : Nat → Term n
  | 0 => .zero
  | j+1 => Theory.Compile.base j

def input (k : Nat) (p a : Term n) :=
  Theory.Compile.TowerReplay.ready k.pred (.binary (compile k) p a) (deniedCtx (rendered a) (context k)) .zero

def prepare (k : Nat) (checked : Proof Δ (.eq (.binary (Theory.check k) p a) .one)) :
    Proof Δ (input k p a) := by
  cases k with
  | zero =>
    have ok := proofTreeValid 0 checked
    exact .conjIntro (Books.admit 0 (.conjLeft ok)) (.conjRight ok)
  | succ j => exact prepared (checkProofCut j checked)

def target (m : Nat) (A : Signed.Formula) : Term (m+1) :=
  .binary .conclusionAt (.numeral A.code) (Theory.packed (Reflection.variables m))

def root (k m : Nat) (A : Signed.Formula) :=
  let xs := Reflection.variables m
  Formula.conj (input k (.var 0) (target m A))
    (Answers.oracle A .one (Answers.pack xs))

def start (k m : Nat) (A : Signed.Formula) (ok : A.arity ≤ m) :
    Proof [(NumberTerms.formula (Reflection.variables m) A).neg,Theory.premise k m A] (root k m A) :=
  .conjIntro (prepare k (.logical (.premise (.succ .zero))))
    (Answers.start (by simpa only [Reflection.variables,List.length_ofFn] using ok) (.logical (.premise .zero)))

def startInPRA (k m : Nat) (A : Signed.Formula) (ok : A.arity ≤ m) :
    Proof [] (Formula.close (m+1) (.imp (Theory.premise k m A)
      (.imp (NumberTerms.formula (Reflection.variables m) A).neg (root k m A)))) :=
  Proof.close (.impIntro (.impIntro (start k m A ok)))

end TimeTravelZF.Inaccessible.Induction.Denial
