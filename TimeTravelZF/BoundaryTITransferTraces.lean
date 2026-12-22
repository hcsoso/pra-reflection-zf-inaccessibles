import TimeTravelZF.CertificateSessionMinimumSeedProposalBookTermsVariable
import TimeTravelZF.BoundaryTITransferAll
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer
open Aux Aux.F Aux.Der Aux.Rows Aux.Replay.Numeric
open Aux.Union (tail)

open Aux.Trace

def traceFailure (C D : F) :=
  F.exN (.exN (.ex (.ex (.ex (.conj (represents (.var 1) 2)
    (.conj (represents (.var 0) 1) (.conj C D.neg)))))))

def operation (o : Op) := o.rel.test 2 1 0
def result (o : Op) := represents (o.result (.var 1) (.var 0)) 0

def extract (o : Op) (run : o.Extract) : Book := by
  refine bookOf (traceFailure (operation o) (result o)) (by cases o <;> decide) ?_
  refine witnessN (List.mem_cons_self ..) (witnessN (List.mem_cons_self ..)
    (witness (List.mem_cons_self ..) (witness (List.mem_cons_self ..)
      (witness (List.mem_cons_self ..) ?_))))
  refine unpack (List.mem_cons_self ..) (unpack (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (unpack (List.mem_cons_of_mem _ (List.mem_cons_self ..)) ?_))
  exact run (p := .var 1) (j := .var 0) (x := 2) (y := 1) (z := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (tail (tail (List.mem_cons_self ..))) (tail (List.mem_cons_self ..))
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))

def construct (o : Op) (run : o.Construct) : Book := by
  refine bookOf (traceFailure (result o) (operation o)) (by cases o <;> decide) ?_
  refine witnessN (List.mem_cons_self ..) (witnessN (List.mem_cons_self ..)
    (witness (List.mem_cons_self ..) (witness (List.mem_cons_self ..)
      (witness (List.mem_cons_self ..) ?_))))
  refine unpack (List.mem_cons_self ..) (unpack (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (unpack (List.mem_cons_of_mem _ (List.mem_cons_self ..)) ?_))
  exact run (p := .var 1) (i := .var 0) (x := 2) (y := 1) (z := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (tail (tail (List.mem_cons_self ..))) (tail (List.mem_cons_self ..))
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))

def traces := [extract .plus Op.extractAddition, construct .plus Op.addition,
  extract .times Op.extractMultiplication, construct .times Op.multiplication]

def transferBooks := catalogue ++ traces ++ [variableRead, variableGive]

end TimeTravelZF.Inaccessible.Induction.Transfer
