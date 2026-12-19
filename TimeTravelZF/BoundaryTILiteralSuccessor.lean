import TimeTravelZF.BoundaryTILiteralBook
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer.Literal
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Library TreeScan.Library.Partial
variable {n : Nat} {Δ : List (Formula n)}
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs
open Source.Quote (form)
open Library.Encode (val)

open Aux.Rows (represents)

def successorBody : F :=
  .ex (.ex (.conj (.conj (represents (.var 0) 1) (Rows.successor 0 1))
    (represents (.succ (.var 0)) 0).neg))

def scanner (q : Program 3) := eitherP (rule successorBody) (eitherP cutRule q)

def successorInPRA (q : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all
      (lawAt transferBooks (scanner q) successorBody (.var 3) (.var 2) (.var 1) (.var 0)))))) :=
  invokeInPRA transferBooks ⟨2,by decide⟩ successorBody rfl
    (.first .here) (.second (.first .here))

def successorReturnInPRA (B : F) (q : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all
      (.imp (enabled (rule successorBody) q (.var 3) (.var 2))
        (.imp (promise successorBody B (.var 1) (.var 0))
          (output successorBody B (.var 3) (.var 2) (.var 1) (.var 0)))))))) :=
  inspectInPRA successorBody B q

end TimeTravelZF.Inaccessible.Induction.Transfer.Literal
