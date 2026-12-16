import TimeTravelZF.ReplaceTrim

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

open Source.Family (filterTestP imageTestP shiftTest shiftIssue issueCode fourthCode thirdCode)

def issueCtx := C imageTestP.neg.ex.p thirdCode.p

def compareProgram (p : Program 2) :=
  let trimmed := trimTest (Source.weakenP p reduced)
  let read := readProgram 0 shiftTest.p filterTestP.p raisedCtx trimmed
  Source.Matrix.flipP imageTestP.neg.ex.p thirdCode.p
    (Source.weakenP (Source.Matrix.witnessP imageTestP.neg.p issueCode.p read) issueCtx)

def compareCheck (extra : Program 3)
    (sc : Proof Δ (fitsAt d a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a))
    (child : Proof Δ (Checked (scan extra) xs p fourthCode.p)) :
    Proof Δ (Checked (scan extra) xs (compareProgram p) thirdCode.p) := by
  have len : Length issueCtx 5 := .more (.more (.more (.more (.more (.nil)))))
  have size : Length raisedCtx 5 := .more (.more (.more (.more (.more (.nil)))))
  have startSub : Proof Δ (Sub xs issueCtx 4 issueCode.p) :=
    (Witness.add (here xs _ _) (Witness.add (later _ (here xs _ _)) (Witness.add (later _ (later _ (later _ (here xs _ _)))) (Witness.add (later _ (later _ (later _ (later _ (here xs _ _))))) (done xs _)))))
  have endSub : Proof Δ (Sub xs reduced 4 fourthCode.p) :=
    (Witness.add (here xs _ _) (Witness.add (later _ (here xs _ _)) (Witness.add (later _ (later _ (later _ (later _ (later _ (later _ (here xs _ _))))))) (Witness.add (later _ (later _ (later _ (later _ (later _ (later _ (later _ (here xs _ _)))))))) (done xs _)))))
  refine Witness.flip (paths extra).toPaths (retain extra 5) (u := imageTestP.neg.ex.p)
    (later _ (here xs _ _)) (self xs len) ?_
  refine keep (retain extra 4) startSub ?_
  refine Witness.witness (paths extra) (u := imageTestP.neg.p) (here xs _ _) (issueLift sc e) ?_
  exact readAll extra 0 size (retain extra 6) (retain extra 7) (issueOpen sc e)
    (later _ (later _ (here xs _ _))) (trimCheck extra (keep (retain extra 4) endSub child))

def compareStep (extra : Program 3)
    (sc : Proof Δ (fitsAt d a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a))
    (next : Source.Family.Plan 2 4 Source.Family.fourthCtx)
    (child : Proof Δ (Checked (scan extra) xs (next fourthCode).p fourthCode.p)) :
    Proof Δ (Checked (scan extra) xs (Source.Family.compareStep next thirdCode).p thirdCode.p) :=
  compareCheck extra sc e child

end TreeScan.Replace

end TimeTravelZF.Aux.Replay.Numeric.Internal
