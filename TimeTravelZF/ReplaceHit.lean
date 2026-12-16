import TimeTravelZF.ReplaceLookup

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

open Source.Family (lookupCode lookupShift seventhCode)

def matchOutput := (atom (sameAt 3 0)).p
def deniedMember := (atom (belongsAt 3 5)).neg.p
def tripleCtx := triple (rawMem 5) matchOutput deniedMember
def testBody := both (Witness.point 5) (atom (sameAt 4 0)).p
def openedTest := C (deny (both (rawMem 5) matchOutput)) tripleCtx
def unequal := C (deny matchOutput) tripleCtx

def rejectHit :=
  let left := clashP (rawMem 5) (C (deny (rawMem 5)) openedTest)
  let right := cellP 1 (fixed 1 unequal) (C (deny matchOutput) openedTest)
    (clashP matchOutput unequal) (constNat 2 0)
  Source.Clause.openP testBody (constNat 2 0) tripleCtx
    (Source.Clause.branch (rawMem 5) matchOutput openedTest left right)

def rejectHitProof (extra : Program 3) (xs : Fin 2 → Term n) :
    Proof Δ (Checked (scan extra) xs rejectHit tripleCtx) := by
  have mem : Proof Δ (Has xs tripleCtx (deny (fixed 10 testBody))) := by
    have h : Proof Δ (Has xs tripleCtx deniedMember) := (later _ (later _ (here xs _ _)))
    unfold deniedMember at h
    rw [Der.belongsBody] at h
    exact h
  have inst : On Δ xs instantiateIndex 0 0 testBody (both (rawMem 5) matchOutput) :=
    Witness.bothP (raw xs popHead (popped 5)) (same (opening 0 0) xs 4 0)
  refine Witness.instantiate (paths extra) mem (renamed inst) ?_
  refine Witness.split (paths extra).toPaths (u := rawMem 5) (v := matchOutput) (here xs _ _) ?_ ?_
  · exact Witness.close (paths extra).toPaths (u := rawMem 5) (later _ (later _ (here xs _ _))) (here xs _ _)
  have sub : Proof Δ (Sub xs (C (deny matchOutput) openedTest) 4 unequal) :=
    (Witness.add (here xs _ _) (Witness.add (later _ (later _ (here xs _ _))) (Witness.add (later _ (later _ (later _ (here xs _ _)))) (Witness.add (later _ (later _ (later _ (later _ (here xs _ _))))) (done xs _)))))
  exact explicitKeep (retain extra 4) sub
    (Witness.close (paths extra).toPaths (u := matchOutput) (later _ (later _ (here xs _ _))) (here xs _ _))

def lookupLift (sc : Proof Δ (fitsAt d a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a)) :
    Shift Δ xs lookupCode.p lookupShift.p :=
  Witness.cons (hit sc e (lifting 5) 4 0)
    (Witness.cons (raw xs (raises 0) (raises 5))
      (Witness.cons (move (lifting 5) 0 2 sc e)
        (Witness.cons (Witness.negP (member xs (raises 2) (raises 4)))
          (Witness.cons (functionLaw sc e (lifting 5) 5) (Witness.empty xs)))))

def hitPair := (pairP 1 0 7).p
def hitBody := both (rawMem 5) hitPair
def hitCtx := C hitBody lookupShift.p
def hitFacts := C (rawMem 5) (C hitPair hitCtx)
def hitProgram (p : Program 2) :=
  Source.Matrix.witnessP hitBody lookupCode.p
    (Source.Matrix.unpackP (rawMem 5) hitPair hitCtx
      (cutP matchOutput hitFacts (Source.weakenP rejectHit (C matchOutput hitFacts))
        (Source.weakenP p (C (deny matchOutput) hitFacts))))

def hitCheck (extra : Program 3)
    (sc : Proof Δ (fitsAt d a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a))
    (child : Proof Δ (Checked (scan extra) xs p seventhCode.p)) :
    Proof Δ (Checked (scan extra) xs (hitProgram p) lookupCode.p) := by
  have pos : Proof Δ (Sub xs (C matchOutput hitFacts) 3 tripleCtx) :=
    (Witness.add (later _ (here xs _ _)) (Witness.add (here xs _ _) (Witness.add (later _ (later _ (later _ (later _ (later _ (later _ (later _ (here xs _ _)))))))) (done xs _))))
  have neg : Proof Δ (Sub xs (C (deny matchOutput) hitFacts) 5 seventhCode.p) :=
    (Witness.add (later _ (later _ (later _ (later _ (later _ (later _ (later _ (later _ (here xs _ _))))))))) (Witness.add (later _ (later _ (later _ (later _ (later _ (here xs _ _)))))) (Witness.add (later _ (later _ (later _ (later _ (later _ (later _ (here xs _ _))))))) (Witness.add (later _ (later _ (here xs _ _))) (Witness.add (here xs _ _) (done xs _))))))
  refine Witness.witness (paths extra) (u := hitBody) (here xs _ _) (lookupLift sc e) ?_
  refine Witness.unpack (paths extra).toPaths (u := rawMem 5) (v := hitPair) (here xs _ _) ?_
  exact Witness.cut (paths extra).toPaths (u := matchOutput)
    (keep (retain extra 3) pos (rejectHitProof extra xs)) (keep (retain extra 5) neg child)

def hitStep (extra : Program 3)
    (sc : Proof Δ (fitsAt d a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a))
    (next : Source.Family.Plan 2 7 Source.Family.seventhCtx)
    (child : Proof Δ (Checked (scan extra) xs (next seventhCode).p seventhCode.p)) :
    Proof Δ (Checked (scan extra) xs (Source.Family.hitStep next lookupCode).p lookupCode.p) :=
  hitCheck extra sc e child

end TreeScan.Replace

end TimeTravelZF.Aux.Replay.Numeric.Internal
