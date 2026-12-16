import TimeTravelZF.ReplaceChoose

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Replace
open Script.Scan Lowering ZF.Bisimulation Witness
open Source.Family (atom pairP uniqueP functionalP outputP imageP hitP boundP filterP)
open Source.Schema (selectP relationP prepend)
open Separate (Change lifting opening)
open Transfer (atMap)
local notation "C" => Source.Matrix.cons

variable {a b d k x y : Term n} {xs : Fin 2 → Term n}
variable {s p g u v f h : Program 2} {q : Program 3}
variable {c j l m : Nat} {σ : Nat → Nat}

open Source.Family (firstCode secondCode thirdCode secondShift)
open Source.Schema (single)

def filtered := C filterP.p secondShift.p
def childCtx := C (Source.Family.imageP 1 2).neg.p filtered
def filterProgram (p : Program 2) :=
  let no := Source.weakenP (Source.Family.filterWith Source.Family.separationBase)
    (C filterP.ex.neg.p secondCode.p)
  let yes := Source.Clause.openP (Source.Family.imageP 2 3).p (constNat 2 0) filtered
    (Source.weakenP p childCtx)
  choose filterP.p Source.Family.filterLift.p secondCode.p secondShift.p yes no

def filterProof (extra : Program 3) (sc : Proof Δ (fitsAt (Ax.limit 8 k) a))
    (e : Proof Δ (.eq (.app (.proj 0) xs) a)) (r : Proof Δ (.eq (.app (.proj 1) xs) k))
    (child : Proof Δ (Checked (scan extra) xs p thirdCode.p)) :
    Proof Δ (Checked (scan extra) xs (filterProgram p) secondCode.p) := by
  have len : Length secondShift.p 3 := .more (.more (.more .nil))
  have sub : Proof Δ (Sub xs childCtx 4 thirdCode.p) :=
    Witness.add (later _ (here xs _ _)) (Witness.add (here xs _ _)
      (Witness.add (later _ (later _ (here xs _ _)))
        (Witness.add (later _ (later _ (later _ (here xs _ _)))) (done xs _))))
  refine chooseProof extra len (retain extra 4) (u := filterP.p)
    (filterLift sc e) (second sc e) ?_ ?_
  · exact Witness.instantiate (paths extra) (j := 0) (u := (Source.Family.imageP 2 3).p)
      (v := (Source.Family.imageP 1 2).p) (later _ (later _ (later _ (here xs _ _))))
      (renamed (openImage sc e)) (keep (retain extra 4) sub child)
  · exact keep (retain extra 1) (Witness.add (here xs _ _) (done xs _))
      (filterChecked (more extra) sc e r)

def start (extra : Program 3) (k a : Term n) (sc : Proof Δ (fitsAt (Ax.limit 8 k) a))
    (next : Source.Family.Plan 2 3 Source.Family.thirdCtx)
    (child : Proof Δ (Checked (scan extra) (inputs a k) (next thirdCode).p thirdCode.p)) :
    Proof Δ (Single.rawAt (scan extra)
      (.binary (Source.Family.replaceBase (Source.Family.filterStep next)).p a k)
      (Close.goalCtx (.unary Close.rep a))) := by
  have e : Proof Δ (.eq (.app (.proj 0) (inputs a k)) a) := .equation (.proj 0 _)
  have r : Proof Δ (.eq (.app (.proj 1) (inputs a k)) k) := .equation (.proj 1 _)
  have ok := startProof extra sc e (filterProof extra sc e r child)
  exact transport (.refl _) (Close.singletonEq (statement sc e).symmEq).symmEq ok

end TreeScan.Replace

end TimeTravelZF.Aux.Replay.Numeric.Internal
