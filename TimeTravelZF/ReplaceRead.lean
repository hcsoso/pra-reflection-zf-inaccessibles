import TimeTravelZF.ReplaceStart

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

def readProgram (i : Nat) (u v g p : Program 2) :=
  let denied := C (fixed 8 (fixed 8 v)) g
  Source.Clause.openP (fixed 8 u) (constNat 2 i) g
    (Source.Matrix.flipP v denied (Source.weakenP p (C v denied)))

def readAll (extra : Program 3) (i : Nat) (len : Length g m)
    (lo : Includes (Keep.rule (m+1)) (scan extra))
    (hi : Includes (Keep.rule (m+2)) (scan extra))
    (inst : On Δ xs instantiateIndex 0 i u v)
    (mem : Proof Δ (Has xs g (fixed 8 (fixed 10 (fixed 8 u)))))
    (child : Proof Δ (Checked (scan extra) xs p (C v g))) :
    Proof Δ (Checked (scan extra) xs (readProgram i u v g p) g) := by
  let t := C (fixed 8 (fixed 8 v)) g
  have sub : Proof Δ (Sub xs (C v t) (m+1) (C v g)) :=
    Witness.add (here xs _ _) (copy len (fun _ z => later _ (later _ z)))
  have size : Length (C v t) (m+2) := .more (.more len)
  exact Witness.instantiate (paths extra) (j := i) (u := fixed 8 u) (v := fixed 8 v)
    mem (renamed (Witness.negP inst))
    (Witness.flip (paths extra).toPaths hi (u := v) (here xs _ _) (self xs size)
      (keep lo sub child))

open Source.Family (filterTestP imageTestP shiftTest shiftIssue issueCode fourthCode thirdCode)
def L := Source.Family.lhs.p
def M := (atom (belongsAt 0 2)).p
def O := (outputP 0 3 4).p
def deny (u : Program 2) := fixed 8 u
def raisedCtx := C imageTestP.neg.p shiftIssue.p
def compared := C filterTestP.p raisedCtx
def reduced := C O (C (deny M) compared)

def issueLift (sc : Proof Δ (fitsAt d a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a)) :
    Shift Δ xs issueCode.p shiftIssue.p := by
  have out : On Δ xs liftIndex 1 0 O (outputP 0 4 5).p :=
    output sc e (lifting 2).below 0 3
  have left : On Δ xs liftIndex 1 0 L M := member xs (Witness.holds 0) (raisesUnder 0)
  exact Witness.cons (Witness.exP (Witness.negP (Witness.iffP left out)))
    (Witness.cons (all (Witness.iffP left (Witness.bothP
      (member xs (Witness.holds 0) (raisesUnder 1)) out)))
      (Witness.cons (collect sc e (lifting 2) 1 2)
        (Witness.cons (functionLaw sc e (lifting 2) 2) (Witness.empty xs))))

def issueOpen (sc : Proof Δ (fitsAt d a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a)) :
    On Δ xs instantiateIndex 0 0 shiftTest.p filterTestP.p :=
  Witness.iffP (member xs popHead (popped 1))
    (Witness.bothP (member xs popHead (popped 2)) (output sc e (opening 3 0) 0 4))

end TreeScan.Replace

end TimeTravelZF.Aux.Replay.Numeric.Internal
