import TimeTravelZF.WitnessBook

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
def claim := (rawLeft.iff rawRight).p
def expanded (g : Program 2) := C (rawLeft.imp rawRight).p (C (rawRight.imp rawLeft).p (C claim g))
def readProgram (g p : Program 2) :=
  let b := C claim (readCtx g)
  let child := Source.Matrix.unpackP (rawLeft.imp rawRight).p (rawRight.imp rawLeft).p (C claim g) p
  Source.Clause.openP rawBody (constNat 2 0) g (Source.Matrix.flipP claim (readCtx g)
    (Source.weakenP child b))

def readProof (paths : Compare.BinderPaths q)
    (small : Includes (Keep.rule (m+1)) q) (big : Includes (Keep.rule (m+2)) q)
    (len : Length g m)
    (sc : Proof Δ (fitsAt d a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a))
    (law : Proof Δ (Has xs g (lawP 2 3 4).p))
    (child : Proof Δ (Checked q xs p (expanded g))) :
    Proof Δ (Checked q xs (readProgram g p) g) := by
  let b := C claim (readCtx g)
  have sub : Proof Δ (Sub xs b (m+1) (C claim g)) :=
    add (here xs claim _) (copy len (fun _ z => later claim (later _ z)))
  have size : Length b (m+2) := .more (.more len)
  refine read paths sc e law (flip paths.toPaths big (u := claim)
    (here xs _ g) (self xs size) (keep small sub ?_))
  exact unpack paths.toPaths (u := (rawLeft.imp rawRight).p) (v := (rawRight.imp rawLeft).p)
    (here xs claim g) child

def rep := (atom (sameAt 1 0)).p
def point (i : Nat) := (atom (.mem 0 (i+1))).p
def selected (i : Nat) (h : Program 2) := C (point i) (C rep h)
def takeProgram (i : Nat) (g h p : Program 2) :=
  let a := both (point i) rep
  let b := C a h
  Source.Matrix.witnessP a g
    (Source.Matrix.unpackP (point i) rep b (Source.weakenP p (selected i b)))

def takeProof (paths : Compare.BinderPaths q) (path : Includes (Keep.rule (m+2)) q)
    (i : Nat) (len : Length h m) (shift : Shift Δ xs g h)
    (mem : Proof Δ (Has xs g (atom (belongsAt 0 i)).p))
    (child : Proof Δ (Checked q xs p (selected i h))) :
    Proof Δ (Checked q xs (takeProgram i g h p) g) := by
  let b := C (both (point i) rep) h
  have sub : Proof Δ (Sub xs (selected i b) (m+2) (selected i h)) :=
    add (here xs _ _) (add (later _ (here xs _ _))
      (copy len (fun _ z => later _ (later _ (later _ z)))))
  have hit : Proof Δ (Has xs g (fixed 10 (both (point i) rep))) := by
    rw [Der.belongsBody] at mem
    exact mem
  refine witness paths hit shift ?_
  exact unpack paths.toPaths (u := point i) (v := rep) (here xs _ h) (keep path sub child)

end TreeScan.Witness

end TimeTravelZF.Aux.Replay.Numeric.Internal
