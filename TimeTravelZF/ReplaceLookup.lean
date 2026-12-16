import TimeTravelZF.ReplaceInput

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

open Source.Family (sixthCode lookupCode skipP)

def oldBody := both (rawMem 6) (both (skipP 1 0 7).ex.p (hitP 5 0 6).neg.p)
def fibre := (skipP 1 0 6).p
def found := (hitP 4 0 5).p
def failure := both (fixed 10 fibre) (deny found)
def badInput := both (rawMem 5) failure

def boundOpen (sc : Proof Δ (fitsAt d a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a)) :
    On Δ xs instantiateIndex 0 0 oldBody badInput :=
  Witness.bothP (raw xs popHead (popped 5))
    (Witness.bothP (Witness.exP (move (opening 5 0).below 1 0 sc e))
      (Witness.negP (hit sc e (opening 5 0) 5 0)))

def atInput := C (deny badInput) sixthCode.p
def failed := C (deny failure) atInput
def emptyFibre := C (deny (fixed 10 fibre)) failed
def notMissing := C (deny (deny found)) failed
def withHit := C found notMissing

def lookupProgram (p : Program 2) :=
  let emptyBranch := Source.Clause.openP fibre (constNat 2 2) emptyFibre
    (clashP newPair (C (deny newPair) emptyFibre))
  let positive := Source.Matrix.flipP found notMissing (Source.weakenP p withHit)
  Source.Clause.openP oldBody (constNat 2 0) sixthCode.p
    (Source.Clause.branch (rawMem 5) failure atInput
      (clashP (rawMem 5) (C (deny (rawMem 5)) atInput))
      (Source.Clause.branch (fixed 10 fibre) (deny found) failed emptyBranch positive))

def lookupCheck (extra : Program 3)
    (sc : Proof Δ (fitsAt d a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a))
    (child : Proof Δ (Checked (scan extra) xs p lookupCode.p)) :
    Proof Δ (Checked (scan extra) xs (lookupProgram p) sixthCode.p) := by
  have len : Length withHit 9 := .more (.more (.more (.more (.more (.more (.more (.more (.more (.nil)))))))))
  have sub : Proof Δ (Sub xs withHit 5 lookupCode.p) :=
    (Witness.add (here xs _ _) (Witness.add (later _ (later _ (later _ (later _ (here xs _ _))))) (Witness.add (later _ (later _ (later _ (later _ (later _ (here xs _ _)))))) (Witness.add (later _ (later _ (later _ (later _ (later _ (later _ (here xs _ _))))))) (Witness.add (later _ (later _ (later _ (later _ (later _ (later _ (later _ (later _ (here xs _ _))))))))) (done xs _))))))
  refine Witness.instantiate (paths extra) (j := 0) (u := oldBody) (v := badInput)
    (later _ (later _ (later _ (here xs _ _)))) (renamed (boundOpen sc e)) ?_
  refine Witness.split (paths extra).toPaths (u := rawMem 5) (v := failure) (here xs _ _) ?_ ?_
  · exact Witness.close (paths extra).toPaths (u := rawMem 5) (later _ (later _ (here xs _ _))) (here xs _ _)
  refine Witness.split (paths extra).toPaths (u := fixed 10 fibre) (v := deny found) (here xs _ _) ?_ ?_
  · refine Witness.instantiate (paths extra) (j := 2) (u := fibre) (v := newPair)
      (here xs _ _) (renamed (move (opening 5 2) 1 0 sc e)) ?_
    exact Witness.close (paths extra).toPaths (u := newPair) (later _ (later _ (later _ (later _ (later _ (here xs _ _)))))) (here xs _ _)
  exact Witness.flip (paths extra).toPaths (retain extra 9) (u := found) (here xs _ _)
    (self xs len) (keep (retain extra 5) sub child)

def lookupStep (extra : Program 3)
    (sc : Proof Δ (fitsAt d a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a))
    (next : Source.Family.Plan 2 6 Source.Family.lookupCtx)
    (child : Proof Δ (Checked (scan extra) xs (next lookupCode).p lookupCode.p)) :
    Proof Δ (Checked (scan extra) xs (Source.Family.lookup next sixthCode).p sixthCode.p) :=
  lookupCheck extra sc e child

end TreeScan.Replace

end TimeTravelZF.Aux.Replay.Numeric.Internal
