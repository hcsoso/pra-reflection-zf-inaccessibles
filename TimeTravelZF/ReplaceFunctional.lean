import TimeTravelZF.ReplaceStock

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

open Source.Family (seventhCode chosenCode chosenShift)

def choiceBody (i r : Nat) := both (pairP i 0 r).p (uniqueP i r).p
def choiceAt (i r : Nat) := fixed 10 (choiceBody i r)
def premise := (atom (belongsAt 1 6)).p
def original := implies (atom (belongsAt 0 7)).p (choiceAt 1 9)
def specialized := implies premise (choiceAt 2 8)
def given := C specialized seventhCode.p
def noMember := C (deny premise) given
def doubleChoice := C (deny (deny (choiceAt 2 8))) given
def available := C (choiceAt 2 8) doubleChoice

def specializeLaw (sc : Proof Δ (fitsAt d a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a)) :
    On Δ xs instantiateIndex 0 1 original specialized := by
  let t := opening 6 1
  have inst : On Δ xs instantiateIndex 0 1 original specialized :=
    Witness.impP (member xs (t.index 0) (t.index 7))
      (Witness.exP (Witness.bothP (move t.below 1 0 sc e)
      (all (Witness.impP (move t.below.below 2 0 sc e) (same t.below.below xs 0 1)))))
  exact @inst

def chosenLift (sc : Proof Δ (fitsAt d a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a)) :
    Shift Δ xs chosenCode.p chosenShift.p := by
  let t := lifting 6
  have lift : On Δ xs liftIndex 0 0 (choiceAt 2 8) (choiceAt 3 9) :=
    Witness.exP (Witness.bothP (move t.below 2 0 sc e)
      (all (Witness.impP (move t.below.below 3 0 sc e) (same t.below.below xs 0 1))))
  exact Witness.cons lift (Witness.cons (move t 1 3 sc e) (Witness.cons (move t 1 0 sc e)
    (Witness.cons (Witness.negP (same t xs 3 0)) (Witness.empty xs))))

def functionalProgram (p : Program 2) :=
  let left := Source.weakenP rawBook.address noMember
  let right := Source.Matrix.flipP (choiceAt 2 8) doubleChoice (Source.weakenP p available)
  readProgram 1 original specialized seventhCode.p
    (Source.Clause.branch premise (deny (choiceAt 2 8)) given left right)

def functionalCheck (extra : Program 3) (sc : Proof Δ (fitsAt d a))
    (child : Proof Δ (Checked (full extra) (inputs a k) p chosenCode.p)) :
    Proof Δ (Checked (full extra) (inputs a k) (functionalProgram p) seventhCode.p) := by
  let xs := inputs a k
  let b := books extra
  have e : Proof Δ (.eq (.app (.proj 0) xs) a) := .equation (.proj 0 xs)
  have len : Length seventhCode.p 5 := .more (.more (.more (.more (.more (.nil)))))
  have size : Length available 8 := .more (.more (.more (.more (.more (.more (.more (.more (.nil))))))))
  have neg : Proof Δ (Sub xs noMember 2 rawBook.context) :=
    (Witness.add (later _ (later _ (later _ (here xs _ _)))) (Witness.add (here xs _ _) (done xs _)))
  have pos : Proof Δ (Sub xs available 4 chosenCode.p) :=
    (Witness.add (here xs _ _) (Witness.add (later _ (later _ (later _ (later _ (later _ (here xs _ _)))))) (Witness.add (later _ (later _ (later _ (later _ (later _ (later _ (here xs _ _))))))) (Witness.add (later _ (later _ (later _ (later _ (later _ (later _ (later _ (here xs _ _)))))))) (done xs _)))))
  refine readAll b 1 len (retain b 6) (retain b 7) (specializeLaw sc e) (here xs _ _) ?_
  refine Witness.split (paths b).toPaths (u := premise) (v := deny (choiceAt 2 8)) (here xs _ _) ?_ ?_
  · exact rawBook.intro (carry b (.first .here)) neg
  exact Witness.flip (paths b).toPaths (retain b 8) (u := choiceAt 2 8) (here xs _ _)
    (self xs size) (keep (retain b 4) pos child)

def functionalStep (extra : Program 3) (sc : Proof Δ (fitsAt d a))
    (next : Source.Family.Plan 2 7 Source.Family.chosenCtx)
    (child : Proof Δ (Checked (full extra) (inputs a k) (next chosenCode).p chosenCode.p)) :
    Proof Δ (Checked (full extra) (inputs a k)
      (Source.Family.functionalStep next seventhCode).p seventhCode.p) :=
  functionalCheck extra sc child

end TreeScan.Replace

end TimeTravelZF.Aux.Replay.Numeric.Internal
