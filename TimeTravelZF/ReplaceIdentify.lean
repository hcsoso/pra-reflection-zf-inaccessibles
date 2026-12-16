import TimeTravelZF.ReplaceFunctional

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

open Source.Family (chosenCode chosenShift)
def lawBody := implies (pairP 3 0 9).p (atom (sameAt 0 1)).p
def equivalent (i : Nat) := (atom (sameAt i 0)).p
def candidate (i : Nat) := (pairP 2 i 8).p
def instanceBody (i : Nat) := implies (candidate i) (equivalent i)

def openLaw (i : Nat) (sc : Proof Δ (fitsAt d a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a)) :
    On Δ xs instantiateIndex 0 i lawBody (instanceBody i) :=
  Witness.impP (move (opening 7 i) 3 0 sc e) (same (opening 7 i) xs 0 1)

def identifyProgram (i : Nat) (g p : Program 2) :=
  let r := equivalent i
  let b := candidate i
  let t := C (instanceBody i) g
  let h := C (deny (deny r)) t
  let left := clashP b (C (deny b) t)
  let right := Source.Matrix.flipP r h (Source.weakenP p (C r h))
  readProgram i lawBody (instanceBody i) g (Source.Clause.branch b (deny r) t left right)

def identifyCheck (extra : Program 3) (i : Nat) (len : Length g m) (bound : m + 3 ≤ 32)
    (sc : Proof Δ (fitsAt d a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a))
    (law : Proof Δ (Has xs g (uniqueP 2 8).p))
    (pos : Proof Δ (Has xs g (candidate i)))
    (child : Proof Δ (Checked (scan extra) xs p (C (equivalent i) g))) :
    Proof Δ (Checked (scan extra) xs (identifyProgram i g p) g) := by
  let t := C (instanceBody i) g
  let r := equivalent i
  let h := C r (C (deny (deny r)) t)
  have size : Length h (m+3) := .more (.more (.more len))
  have sub : Proof Δ (Sub xs h (m+1) (C r g)) :=
    Witness.add (here xs _ _) (copy len (fun _ z => later _ (later _ (later _ z))))
  have lo := retain extra (m+1) (by omega) (by omega)
  refine readAll extra i len lo (retain extra (m+2) (by omega) (by omega))
    (openLaw i sc e) law ?_
  refine Witness.split (paths extra).toPaths (u := candidate i) (v := deny r) (here xs _ _) ?_ ?_
  · exact Witness.close (paths extra).toPaths (u := candidate i) (later _ (later _ pos)) (here xs _ _)
  exact Witness.flip (paths extra).toPaths (retain extra (m+3) (by omega) bound)
    (u := r) (here xs _ _) (self xs size) (keep lo sub child)

def distinguished := C (choiceBody 2 8) chosenShift.p
def uniquenessCtx := C (candidate 0) (C (uniqueP 2 8).p distinguished)
def oneCompared := C (equivalent 4) uniquenessCtx
def bothCompared := C (equivalent 1) oneCompared

def coincideProgram :=
  let last := Source.weakenP joinBook.address bothCompared
  let identifyBoth := identifyProgram 4 uniquenessCtx (identifyProgram 1 oneCompared last)
  Source.Matrix.witnessP (choiceBody 2 8) chosenCode.p
    (Source.Matrix.unpackP (candidate 0) (uniqueP 2 8).p distinguished identifyBoth)

def coincideCheck (extra : Program 3) (k : Term n) (sc : Proof Δ (fitsAt d a)) :
    Proof Δ (Checked (full extra) (inputs a k) coincideProgram chosenCode.p) := by
  let xs := inputs a k
  let b := books extra
  have e : Proof Δ (.eq (.app (.proj 0) xs) a) := .equation (.proj 0 xs)
  have len : Length uniquenessCtx 7 := .more (.more (.more (.more (.more (.more (.more (.nil)))))))
  have sub : Proof Δ (Sub xs bothCompared 3 joinBook.context) :=
    (Witness.add (later _ (here xs _ _)) (Witness.add (here xs _ _) (Witness.add (later _ (later _ (later _ (later _ (later _ (later _ (later _ (later _ (here xs _ _))))))))) (done xs _))))
  refine Witness.witness (paths b) (u := choiceBody 2 8) (here xs _ _) (chosenLift sc e) ?_
  refine Witness.unpack (paths b).toPaths (u := candidate 0) (v := (uniqueP 2 8).p) (here xs _ _) ?_
  refine identifyCheck b 4 len (by decide) sc e (later _ (here xs _ _)) (later _ (later _ (later _ (later _ (here xs _ _))))) ?_
  refine identifyCheck b 1 (.more len) (by decide) sc e (later _ (later _ (here xs _ _))) (later _ (later _ (later _ (later _ (later _ (later _ (here xs _ _))))))) ?_
  exact joinBook.intro (carry b (.second (.first .here))) sub

def coincide (extra : Program 3) (k : Term n) (sc : Proof Δ (fitsAt d a)) :
    Proof Δ (Checked (full extra) (inputs a k) (Source.Family.coincide chosenCode).p chosenCode.p) :=
  coincideCheck extra k sc

end TreeScan.Replace

end TimeTravelZF.Aux.Replay.Numeric.Internal
