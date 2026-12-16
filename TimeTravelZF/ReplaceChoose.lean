import TimeTravelZF.ReplaceCollection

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

def choose (u v g h p f : Program 2) :=
  let ex := fixed 10 u
  cutP ex g (Source.Matrix.witnessP u (C ex g)
    (Source.weakenP p (C u (C v h)))) f

def chooseProof (extra : Program 3) (len : Length h m)
    (path : Includes (Keep.rule (m+1)) (scan extra))
    (lift : On Δ xs liftIndex 0 0 (fixed 10 u) v) (shift : Shift Δ xs g h)
    (yes : Proof Δ (Checked (scan extra) xs p (C u h)))
    (no : Proof Δ (Checked (scan extra) xs f (C (fixed 8 (fixed 10 u)) g))) :
    Proof Δ (Checked (scan extra) xs (choose u v g h p f) g) := by
  have sub : Proof Δ (Sub xs (C u (C v h)) (m+1) (C u h)) :=
    Witness.add (here xs _ _) (copy len (fun _ z => later _ (later _ z)))
  exact Witness.cut (paths extra).toPaths (witness (paths extra)
    (here xs (fixed 10 u) g) (Witness.cons lift shift) (keep path sub yes)) no

def firstUp := C (functionalP 1 2).p (single (Source.Family.imageP 1 2).ex.neg.p)
def collectProgram (p : Program 2) :=
  choose (boundP 0 1 1).p (boundP 0 2 2).ex.p firstCode.p firstUp
    (Source.weakenP p secondCode.p)
    (Source.Family.collectLeaf (Source.Schema.collectMatrix (.proj 0))
      (C (boundP 0 1 1).ex.neg.p firstCode.p))

def collectProof (extra : Program 3) (sc : Proof Δ (fitsAt d a))
    (e : Proof Δ (.eq (.app (.proj 0) xs) a))
    (child : Proof Δ (Checked (scan extra) xs p secondCode.p)) :
    Proof Δ (Checked (scan extra) xs (collectProgram p) firstCode.p) := by
  have len : Length firstUp 2 := .more (.more .nil)
  have lift : On Δ xs liftIndex 0 0 (boundP 0 1 1).ex.p (boundP 0 2 2).ex.p :=
    Witness.exP (collect sc e (lifting 0).below 0 1)
  exact chooseProof extra len (retain extra 3) lift (first sc e 0)
    (keep (retain extra 3) (self xs (.more len)) child)
    (collectLeaf extra sc e (here xs _ _))

def principal := both (functionalP 0 1).p (Source.Family.imageP 0 1).ex.neg.p
def root := single denied
def afterFlip := C principal root
def startProgram (p : Program 2) :=
  let x := (functionalP 0 1).p
  let y := (Source.Family.imageP 0 1).ex.neg.p
  Source.Matrix.flipP principal root (Source.Matrix.unpackP x y afterFlip
    (Source.weakenP (collectProgram p) (C x (C y afterFlip))))

def startProof (extra : Program 3) (sc : Proof Δ (fitsAt d a))
    (e : Proof Δ (.eq (.app (.proj 0) xs) a))
    (child : Proof Δ (Checked (scan extra) xs p secondCode.p)) :
    Proof Δ (Checked (scan extra) xs (startProgram p) root) := by
  have len : Length afterFlip 2 := .more (.more .nil)
  refine Witness.flip (paths extra).toPaths (retain extra 2) (u := principal)
    (here xs _ _) (self xs len) ?_
  refine Witness.unpack (paths extra).toPaths (u := (functionalP 0 1).p)
    (v := (Source.Family.imageP 0 1).ex.neg.p) (here xs _ _) ?_
  exact keep (retain extra 2)
    (Witness.add (here xs _ _) (Witness.add (later _ (here xs _ _)) (done xs _)))
    (collectProof extra sc e child)

end TreeScan.Replace

end TimeTravelZF.Aux.Replay.Numeric.Internal
