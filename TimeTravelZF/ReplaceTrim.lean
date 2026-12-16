import TimeTravelZF.ReplaceRead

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

def pairOut := both M O
def sides := C (implies L pairOut) (C (implies pairOut L) compared)
def facing (x y : Program 2) := C (deny (implies x y)) sides
def faced (x y : Program 2) := C (both x (deny y)) (facing x y)
def evidence (x y : Program 2) := C x (C (deny y) (faced x y))

def turn (x y p : Program 2) :=
  Source.Matrix.flipP (both x (deny y)) (facing x y)
    (Source.Matrix.unpackP x (deny y) (faced x y) p)

def turnProof (extra : Program 3) (x y : Program 2)
    (child : Proof Δ (Checked (scan extra) xs p (evidence x y))) :
    Proof Δ (Checked (scan extra) xs (turn x y p) (facing x y)) := by
  have len : Length (faced x y) 10 := .more (.more (.more (.more (.more (.more (.more (.more (.more (.more (.nil))))))))))
  exact Witness.flip (paths extra).toPaths (retain extra 10) (u := both x (deny y))
    (here xs _ _) (self xs len)
    (Witness.unpack (paths extra).toPaths (u := x) (v := deny y) (here xs _ _) child)

def deniedPair := C (deny (deny pairOut)) (evidence L O)
def gotPair := C pairOut deniedPair
def forwardTest :=
  turn L O (Source.Clause.branch L (deny pairOut) (evidence L O)
    (clashP L (C (deny L) (evidence L O)))
    (Source.Matrix.flipP pairOut deniedPair
      (Source.Matrix.unpackP M O gotPair (clashP O (C M (C O gotPair))))))

def forwardCheck (extra : Program 3) (xs : Fin 2 → Term n) :
    Proof Δ (Checked (scan extra) xs forwardTest (facing L O)) := by
  have len : Length gotPair 14 := .more (.more (.more (.more (.more (.more (.more (.more (.more (.more (.more (.more (.more (.more (.nil))))))))))))))
  refine turnProof extra L O ?_
  refine Witness.split (paths extra).toPaths (u := L) (v := deny pairOut) (later _ (later _ (later _ (later _ (here xs _ _))))) ?_ ?_
  · exact Witness.close (paths extra).toPaths (u := L) (later _ (here xs _ _)) (here xs _ _)
  refine Witness.flip (paths extra).toPaths (retain extra 14) (u := pairOut)
    (here xs _ _) (self xs len) ?_
  refine Witness.unpack (paths extra).toPaths (u := M) (v := O) (here xs _ _) ?_
  exact Witness.close (paths extra).toPaths (u := O) (later _ (here xs _ _)) (later _ (later _ (later _ (later _ (later _ (here xs _ _))))))

def missing := C (deny pairOut) (evidence O L)
def reverseTest (p : Program 2) :=
  turn O L (Source.Clause.branch pairOut (deny L) (evidence O L)
    (Source.Clause.branch M O missing
      (Source.weakenP p (C (deny M) missing)) (clashP O (C (deny O) missing)))
    (clashP (deny L) (C (deny (deny L)) (evidence O L))))

def reverseCheck (extra : Program 3) (child : Proof Δ (Checked (scan extra) xs p reduced)) :
    Proof Δ (Checked (scan extra) xs (reverseTest p) (facing O L)) := by
  have len : Length compared 6 := .more (.more (.more (.more (.more (.more (.nil))))))
  have sub : Proof Δ (Sub xs (C (deny M) missing) 8 reduced) :=
    Witness.add (later _ (later _ (here xs _ _))) (Witness.add (here xs _ _)
      (copy len (fun _ z => later _ (later _ (later _ (later _ (later _ (later _ (later _ (later _ (z)))))))))))
  refine turnProof extra O L ?_
  refine Witness.split (paths extra).toPaths (u := pairOut) (v := deny L) (later _ (later _ (later _ (later _ (later _ (here xs _ _)))))) ?_ ?_
  · refine Witness.split (paths extra).toPaths (u := M) (v := O) (here xs _ _) ?_ ?_
    · exact keep (retain extra 8) sub child
    exact Witness.close (paths extra).toPaths (u := O) (later _ (later _ (here xs _ _))) (here xs _ _)
  exact Witness.close (paths extra).toPaths (u := deny L) (later _ (later _ (here xs _ _))) (here xs _ _)

def trimTest (p : Program 2) :=
  Source.Matrix.unpackP (implies L pairOut) (implies pairOut L) compared
    (Source.Clause.branch (implies L O) (implies O L) sides forwardTest (reverseTest p))

def trimCheck (extra : Program 3) (child : Proof Δ (Checked (scan extra) xs p reduced)) :
    Proof Δ (Checked (scan extra) xs (trimTest p) compared) := by
  refine Witness.unpack (paths extra).toPaths (u := implies L pairOut)
    (v := implies pairOut L) (here xs _ _) ?_
  exact Witness.split (paths extra).toPaths (u := implies L O) (v := implies O L)
    (later _ (later _ (later _ (here xs _ _)))) (forwardCheck extra xs) (reverseCheck extra child)

end TreeScan.Replace

end TimeTravelZF.Aux.Replay.Numeric.Internal
