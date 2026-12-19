import TimeTravelZF.BoundaryTITowerRegister
import TimeTravelZF.TupleTransfer
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer
open Aux Aux.F Aux.Der Aux.Rows Aux.Replay.Numeric
open Aux.Union (tail)

structure Book where
  bad : F
  fits : bad.Fits 0 0
  closed : Source.Closed bad

def bookOf (bad : F) (fit : bad.Fits 0 0) (d : Der 0 0 [bad]) : Book :=
  ⟨bad,fit,⟨d.erase,d.checked⟩⟩

def failure (A B C : F) := F.exN (.ex (.ex (.conj (.conj A B) C.neg)))

def successor : Book := by
  let A := represents (.var 0) 1
  let B := Rows.successor 0 1
  let C := represents (.succ (.var 0)) 0
  refine bookOf (failure A B C) (by decide) ?_
  refine witnessN (List.mem_cons_self ..) (witness (List.mem_cons_self ..)
    (witness (List.mem_cons_self ..) (unpack (List.mem_cons_self ..)
      (unpack (List.mem_cons_self ..) ?_))))
  exact toSucc (i := .var 0) (x := 1) (y := 0) (by decide) (by decide) (by decide)
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (tail (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

def predecessor : Book := by
  let A := represents (.var 0) 1
  let B := represents (.succ (.var 0)) 0
  let C := Rows.successor 0 1
  refine bookOf (failure A B C) (by decide) ?_
  refine witnessN (List.mem_cons_self ..) (witness (List.mem_cons_self ..)
    (witness (List.mem_cons_self ..) (unpack (List.mem_cons_self ..)
      (unpack (List.mem_cons_self ..) ?_))))
  exact fromSucc (i := .var 0) (x := 1) (y := 0) (by decide) (by decide) (by decide)
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (tail (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

def empty : Book := by
  refine bookOf (.ex (.conj (vacant 0) (represents .zero 0).neg)) (by decide) ?_
  refine witness (List.mem_cons_self ..) (unpack (List.mem_cons_self ..) ?_)
  exact toZero (x := 0) (by decide) (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))

def vacantOfZero : Book := by
  refine bookOf (.ex (.conj (represents .zero 0) (vacant 0).neg)) (by decide) ?_
  refine witness (List.mem_cons_self ..) (unpack (List.mem_cons_self ..) ?_)
  exact fromZero (x := 0) (by decide) (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))

end TimeTravelZF.Inaccessible.Induction.Transfer
