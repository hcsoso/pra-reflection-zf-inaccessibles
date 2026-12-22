import TimeTravelZF.BoundaryTITransfer
import TimeTravelZF.VariableRows
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer
open Aux Aux.F Aux.Der Aux.Rows Aux.Replay.Numeric
open Aux.Union (tail)

def variableRead : Book := by
  let A := represents (.var 0) 1
  let B := sameAt 0 1
  let C := represents (.var 0) 0
  refine bookOf (failure A B C) (by decide) ?_
  refine witnessN (List.mem_cons_self ..) (witness (List.mem_cons_self ..)
    (witness (List.mem_cons_self ..) (unpack (List.mem_cons_self ..)
      (unpack (List.mem_cons_self ..) ?_))))
  exact readVariable (i := .var 0) (x := 0) (y := 1) (by decide) (by decide)
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (tail (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

def variableGive : Book := by
  let A := represents (.var 0) 1
  let B := represents (.var 0) 0
  let C := sameAt 0 1
  refine bookOf (failure A B C) (by decide) ?_
  refine witnessN (List.mem_cons_self ..) (witness (List.mem_cons_self ..)
    (witness (List.mem_cons_self ..) (unpack (List.mem_cons_self ..)
      (unpack (List.mem_cons_self ..) ?_))))
  exact giveVariable (i := .var 0) (x := 0) (y := 1) (by decide) (by decide) (by decide)
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (tail (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

end TimeTravelZF.Inaccessible.Induction.Transfer
