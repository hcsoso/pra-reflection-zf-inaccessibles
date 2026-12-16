import TimeTravelZF.ReplaceCompare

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

open Source.Family (fourthCode fourthShift fifthCode fifthShift sixthCode)
open Source.Schema (compareWith atSlots)

def fourthLift (sc : Proof Δ (fitsAt d a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a)) :
    Shift Δ xs fourthCode.p fourthShift.p :=
  Witness.cons (output sc e (lifting 3) 0 3)
    (Witness.cons (Witness.negP (member xs (raises 0) (raises 2)))
      (Witness.cons (collect sc e (lifting 3) 2 3)
        (Witness.cons (functionLaw sc e (lifting 3) 3) (Witness.empty xs))))

def fifthLift (sc : Proof Δ (fitsAt d a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a)) :
    Shift Δ xs fifthCode.p fifthShift.p :=
  Witness.cons (member xs (raises 0) (raises 4))
    (Witness.cons (move (lifting 4) 0 1 sc e)
      (Witness.cons (Witness.negP (member xs (raises 1) (raises 3)))
        (Witness.cons (collect sc e (lifting 4) 3 4)
          (Witness.cons (functionLaw sc e (lifting 4) 4) (Witness.empty xs)))))

def chosenInput := selected 4 fifthShift.p
def newPair := (pairP 0 2 6).p
def changeProgram (p : Program 2) :=
  cutP newPair chosenInput (Source.weakenP p (C newPair chosenInput))
    (compareWith Source.Matrix.matrixP (atSlots (relationP 1 2 6) (.proj 0))
      (atSlots (relationP 0 2 6) (.proj 0)) (C (deny newPair) chosenInput) 1 0)

def changeCheck (extra : Program 3)
    (sc : Proof Δ (fitsAt d a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a))
    (child : Proof Δ (Checked (scan extra) xs p sixthCode.p)) :
    Proof Δ (Checked (scan extra) xs (changeProgram p) chosenInput) := by
  have sub : Proof Δ (Sub xs (C newPair chosenInput) 5 sixthCode.p) :=
    (Witness.add (later _ (here xs _ _)) (Witness.add (here xs _ _) (Witness.add (later _ (later _ (later _ (later _ (later _ (here xs _ _)))))) (Witness.add (later _ (later _ (later _ (later _ (later _ (later _ (here xs _ _))))))) (Witness.add (later _ (later _ (later _ (later _ (later _ (later _ (later _ (here xs _ _)))))))) (done xs _))))))
  let t := C (deny newPair) chosenInput
  have eq : Proof Δ (Has xs t rep) := (later _ (later _ (here xs _ _)))
  have pos : Proof Δ (Has xs t (pairP 1 2 6).p) := (later _ (later _ (later _ (later _ (here xs _ _)))))
  have neg : Proof Δ (Has xs t (deny newPair)) := (here xs _ _)
  refine Witness.cut (paths extra).toPaths (u := newPair) (keep (retain extra 5) sub child) ?_
  exact Transfer.changeInput (Witness.append 10 (Separate.extras (more extra))) sc e
    (.refl (.app t xs)) (memTransport (.refl _) (Ax.quoteAtom xs 0 (by decide) 1 0).symmEq eq)
    pos (memTransport (.refl _) (fixedEq 8 (.refl _)).symmEq neg)

def belongsInput := (atom (belongsAt 0 4)).p
def pairInput := (pairP 0 1 5).p
def inputBody := both belongsInput pairInput
def inputCtx := C inputBody fourthShift.p
def expandedInput := C belongsInput (C pairInput inputCtx)
def inputProgram (p : Program 2) :=
  let change := takeProgram 4 fifthCode.p fifthShift.p (changeProgram p)
  Source.Matrix.witnessP inputBody fourthCode.p
    (Source.Matrix.unpackP belongsInput pairInput inputCtx (Source.weakenP change expandedInput))

def inputCheck (extra : Program 3)
    (sc : Proof Δ (fitsAt d a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a))
    (child : Proof Δ (Checked (scan extra) xs p sixthCode.p)) :
    Proof Δ (Checked (scan extra) xs (inputProgram p) fourthCode.p) := by
  have len : Length fifthShift.p 5 := .more (.more (.more (.more (.more (.nil)))))
  have sub : Proof Δ (Sub xs expandedInput 5 fifthCode.p) :=
    (Witness.add (here xs _ _) (Witness.add (later _ (here xs _ _)) (Witness.add (later _ (later _ (later _ (later _ (here xs _ _))))) (Witness.add (later _ (later _ (later _ (later _ (later _ (here xs _ _)))))) (Witness.add (later _ (later _ (later _ (later _ (later _ (later _ (here xs _ _))))))) (done xs _))))))
  refine Witness.witness (paths extra) (u := inputBody) (here xs _ _) (fourthLift sc e) ?_
  refine Witness.unpack (paths extra).toPaths (u := belongsInput) (v := pairInput) (here xs _ _) ?_
  refine keep (retain extra 5) sub ?_
  exact takeProof (paths extra) (retain extra 7) 4 len (fifthLift sc e)
    (here xs _ _) (changeCheck extra sc e child)

def inputStep (extra : Program 3)
    (sc : Proof Δ (fitsAt d a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a))
    (next : Source.Family.Plan 2 6 Source.Family.sixthCtx)
    (child : Proof Δ (Checked (scan extra) xs (next sixthCode).p sixthCode.p)) :
    Proof Δ (Checked (scan extra) xs (Source.Family.inputStep next fourthCode).p fourthCode.p) :=
  inputCheck extra sc e child

end TreeScan.Replace

end TimeTravelZF.Aux.Replay.Numeric.Internal
