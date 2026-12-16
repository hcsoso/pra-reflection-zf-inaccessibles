import TimeTravelZF.WitnessForward

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Witness
open Script.Scan ZF.Bisimulation Rename Lowering
open Source.Schema (selectP relationP)
open Transfer (atMap)

variable {a b x y d r k : Term n} {s : Program 2} {c j : Nat}

open Source.Family (arg lawP atom rawLeft rawRight forwardCode reverseCode
  reverseOpenCode liftedForward liftedReverse)
variable {xs : Fin 2 → Term n} {p g u v h l : Program 2} {q : Program 3} {m : Nat}

local notation "C" => Source.Matrix.cons

def rBase := selected 2 liftedReverse.p
def rDenied := C rawLeft.neg.p rBase
def rTest := C rawRight.neg.p (expanded rDenied)
def rSplit := Source.Clause.branch rawRight.p rawLeft.neg.p (expanded rDenied)
  (Source.Clause.branch (rawMem 3) (arg 0 4).p rTest
    (clashP (rawMem 3) (C (fixed 8 (rawMem 3)) rTest))
    (Source.Schema.transfer 1 0 4 (.proj 0) (C (arg 0 4).neg.p rTest)))
  (clashP rawLeft.neg.p (C rawLeft.neg.neg.p (expanded rDenied)))

def rCut := cutP rawLeft.p rBase (Source.weakenP (reject 2) (C rawLeft.p rBase))
  (readProgram rDenied rSplit)

def rProgram := Source.Matrix.unpackP (atom (belongsAt 0 2)).p (arg 0 3).p reverseCode.p
  (Source.weakenP (takeProgram 2 reverseOpenCode.p liftedReverse.p rCut)
    (C (atom (belongsAt 0 2)).p (C (arg 0 3).p reverseCode.p)))

def reverseSplit (extra : Program 3) (sc : Proof Δ (fitsAt d a))
    (e : Proof Δ (.eq (.app (.proj 0) xs) a)) :
    Proof Δ (Checked (checker extra) xs rSplit (expanded rDenied)) := by
  refine split (paths extra).toPaths (u := rawRight.p) (v := rawLeft.neg.p) (later _ (here xs _ _)) ?_ ?_
  · refine split (paths extra).toPaths (u := rawMem 3) (v := (arg 0 4).p) (here xs _ _) ?_ ?_
    · exact close (paths extra).toPaths (later _ (later _ (later _ (later _ (later _ (later _ (here xs _ _))))))) (here xs _ _)
    · exact transfer extra (i := 1) (j := 0) (.inl ⟨rfl,rfl⟩) sc e
        (later _ (later _ (later _ (later _ (later _ (later _ (later _ (here xs _ _))))))))
        (later _ (later _ (later _ (later _ (later _ (later _ (later _ (later _ (later _ (here xs _ _)))))))))) (here xs _ _)
  · exact close (paths extra).toPaths (later _ (later _ (later _ (later _ (here xs _ _))))) (here xs _ _)

def reverseCut (extra : Program 3) (sc : Proof Δ (fitsAt d a))
    (e : Proof Δ (.eq (.app (.proj 0) xs) a)) :
    Proof Δ (Checked (checker extra) xs rCut rBase) := by
  have len : Length rDenied 7 := .more (.more (.more (.more (.more (.more (.more .nil))))))
  refine cut (paths extra).toPaths (u := rawLeft.p) ?_ ?_
  · exact fromMember extra 2 (here xs _ _) (later _ (later _ (here xs _ _))) (later _ (later _ (later _ (later _ (later _ (here xs _ _))))))
  · exact readProof (paths extra) (book extra 8 (by decide) (by decide))
      (book extra 9 (by decide) (by decide)) len sc e (later _ (later _ (later _ (later _ (later _ (later _ (here xs _ _)))))))
      (reverseSplit extra sc e)

def backwardProof (extra : Program 3) (sc : Proof Δ (fitsAt d a))
    (e : Proof Δ (.eq (.app (.proj 0) xs) a)) :
    Proof Δ (Checked (checker extra) xs rProgram reverseCode.p) := by
  let t := C (atom (belongsAt 0 2)).p (C (arg 0 3).p reverseCode.p)
  have len : Length liftedReverse.p 4 := .more (.more (.more (.more .nil)))
  have sub : Proof Δ (Sub xs t 4 reverseOpenCode.p) :=
    add (here xs _ _) (add (later _ (here xs _ _))
      (add (later _ (later _ (later _ (here xs _ _)))) (add (later _ (later _ (later _ (later _ (here xs _ _))))) (done xs t))))
  refine unpack (paths extra).toPaths (u := (atom (belongsAt 0 2)).p) (v := (arg 0 3).p)
    (here xs _ _) (keep (book extra 4 (by decide) (by decide)) sub ?_)
  exact takeProof (paths extra) (book extra 6 (by decide) (by decide)) 2 len
    (liftReverse sc e) (here xs _ _) (reverseCut extra sc e)

def backward (extra : Program 3) (sc : Proof Δ (fitsAt d a))
    (e : Proof Δ (.eq (.app (.proj 0) xs) a)) :
    Proof Δ (Checked (checker extra) xs (Source.Family.backward reverseCode).p reverseCode.p) :=
  backwardProof extra sc e

def separationComparison (extra : Program 3) (sc : Proof Δ (fitsAt d a))
    (e : Proof Δ (.eq (.app (.proj 0) xs) a)) :
    Proof Δ (Checked (checker extra) xs Source.Family.comparisonOut.p premises) :=
  comparison (paths extra) (book extra 2 (by decide) (by decide))
    (book extra 5 (by decide) (by decide)) sc e (forward extra sc e) (backward extra sc e)

end TreeScan.Witness

end TimeTravelZF.Aux.Replay.Numeric.Internal
