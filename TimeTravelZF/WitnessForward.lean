import TimeTravelZF.WitnessMember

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

def fBase := selected 1 liftedForward.p
def fNext := C rawRight.neg.neg.p (expanded fBase)
def fBody := C rawRight.p fNext
def fPair := C (rawMem 3) (C (arg 0 4).p fBody)
def fTest := Source.Clause.branch (atom (belongsAt 1 3)).p (arg 1 4).p fPair
  (Source.weakenP (reject 3) (C (negative 3) fPair))
  (Source.Schema.transfer 0 1 4 (.proj 0) (C (arg 1 4).neg.p fPair))

def fSplit := Source.Clause.branch rawLeft.p rawRight.neg.p (expanded fBase)
  (clashP rawLeft.p (C rawLeft.neg.p (expanded fBase)))
  (Source.Matrix.flipP rawRight.p fNext (Source.Matrix.unpackP (rawMem 3) (arg 0 4).p fBody fTest))

def fProgram := takeProgram 1 forwardCode.p liftedForward.p (readProgram fBase fSplit)

def forwardTest (extra : Program 3) (sc : Proof Δ (fitsAt d a))
    (e : Proof Δ (.eq (.app (.proj 0) xs) a)) :
    Proof Δ (Checked (checker extra) xs fTest fPair) := by
  refine split (paths extra).toPaths (u := (atom (belongsAt 1 3)).p) (v := (arg 1 4).p)
    (later _ (later _ (later _ (later _ (later _ (later _ (later _ (later _ (later _ (later _ (here xs _ _))))))))))) ?_ ?_
  · exact fromMember extra 3 (later _ (here xs _ _)) (later _ (later _ (later _ (later _ (later _ (later _ (later _ (later _ (later _ (here xs _ _)))))))))) (here xs _ _)
  · exact transfer extra (i := 0) (j := 1) (.inr ⟨rfl,rfl⟩) sc e
      (later _ (later _ (later _ (later _ (later _ (later _ (later _ (later _ (later _ (here xs _ _)))))))))) (later _ (later _ (here xs _ _))) (here xs _ _)

def forwardSplit (extra : Program 3) (sc : Proof Δ (fitsAt d a))
    (e : Proof Δ (.eq (.app (.proj 0) xs) a)) :
    Proof Δ (Checked (checker extra) xs fSplit (expanded fBase)) := by
  have len : Length fBody 10 :=
    .more (.more (.more (.more (.more (.more (.more (.more (.more (.more .nil)))))))))
  refine split (paths extra).toPaths (u := rawLeft.p) (v := rawRight.neg.p) (here xs _ _) ?_ ?_
  · exact close (paths extra).toPaths (later _ (later _ (later _ (later _ (here xs _ _))))) (here xs _ _)
  · refine flip (paths extra).toPaths (book extra 10 (by decide) (by decide))
      (u := rawRight.p) (here xs _ _) (self xs len) ?_
    exact unpack (paths extra).toPaths (u := rawMem 3) (v := (arg 0 4).p)
      (here xs _ _) (forwardTest extra sc e)

def forwardProof (extra : Program 3) (sc : Proof Δ (fitsAt d a))
    (e : Proof Δ (.eq (.app (.proj 0) xs) a)) :
    Proof Δ (Checked (checker extra) xs fProgram forwardCode.p) := by
  have len : Length liftedForward.p 3 := .more (.more (.more .nil))
  refine takeProof (paths extra) (book extra 5 (by decide) (by decide)) 1 len
    (liftForward sc e) (here xs _ _) ?_
  exact readProof (paths extra) (book extra 6 (by decide) (by decide))
    (book extra 7 (by decide) (by decide)) (.more (.more len)) sc e
    (later _ (later _ (later _ (later _ (here xs _ _))))) (forwardSplit extra sc e)

def forward (extra : Program 3) (sc : Proof Δ (fitsAt d a))
    (e : Proof Δ (.eq (.app (.proj 0) xs) a)) :
    Proof Δ (Checked (checker extra) xs (Source.Family.forward forwardCode).p forwardCode.p) :=
  forwardProof extra sc e

end TreeScan.Witness

end TimeTravelZF.Aux.Replay.Numeric.Internal
