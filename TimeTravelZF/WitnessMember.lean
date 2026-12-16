import TimeTravelZF.WitnessRead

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
def explicitKeep (path : Includes (Keep.rule m) q)
    (sub : Proof Δ (Sub xs g m h)) (ok : Proof Δ (Checked q xs p h)) :
    Proof Δ (Checked q xs (cellP 1 (fixed 1 h) g p (constNat 2 0)) g) := by
  have e := buildCell 1 (fixedEq 1 (Proof.refl (.app h xs))) (Proof.refl (.app g xs))
    (Proof.refl (.app p xs)) (numeralEquation (Δ := Δ) xs 0)
  exact transport ((mapOne lowerCode e).eqTrans (lowerPass 1 (by decide) _ _ _))
    (.refl _) (Keep.intro path sub ok)

def equality (xs : Fin 2 → Term n) :
    On Δ xs instantiateIndex 0 0 (atom (sameAt 2 0)).p rep := by
  refine change (Ax.quoteAtom xs 0 (by decide) 2 0) (Ax.quoteAtom xs 0 (by decide) 1 0) ?_
  intro r k room lev dat
  exact (Target.atRenderedAtom instantiateIndex 0 (by decide) _ _ r k room).eqTrans
    (mapOne (Source.render templates) (mapTwo .nodeCode (.refl _)
      (mapTwo .pairCode (slotAt (popped 1) lev dat) (slotAt popHead lev dat))))

def rawMem (i : Nat) := (atom (.mem 0 i)).p
def negative (i : Nat) := (atom (belongsAt 1 i)).neg.p
def memberCtx (i : Nat) := triple (rawMem i) rep (negative i)
def body (i : Nat) := both (point i) (atom (sameAt 2 0)).p
def openedCtx (i : Nat) := C (fixed 8 (both (rawMem i) rep)) (memberCtx i)
def reject (i : Nat) :=
  let u := rawMem i
  let t := openedCtx i
  let h := C (fixed 8 rep) (memberCtx i)
  let left := clashP u (C (fixed 8 u) t)
  let right := cellP 1 (fixed 1 h) (C (fixed 8 rep) t) (clashP rep h) (constNat 2 0)
  Source.Clause.openP (body i) (constNat 2 0) (memberCtx i) (Source.Clause.branch u rep t left right)

def rejectProof (extra : Program 3) (xs : Fin 2 → Term n) (i : Nat) :
    Proof Δ (Checked (checker extra) xs (reject i) (memberCtx i)) := by
  let h := C (fixed 8 rep) (memberCtx i)
  let t := C (fixed 8 rep) (openedCtx i)
  have mem : Proof Δ (Has xs (memberCtx i) (fixed 8 (fixed 10 (body i)))) := by
    have e : Proof Δ (Has xs (memberCtx i) (negative i)) := later _ (later _ (here xs _ _))
    unfold negative at e
    rw [Der.belongsBody] at e
    exact e
  have inst : On Δ xs instantiateIndex 0 0 (body i) (both (rawMem i) rep) :=
    bothP (raw xs popHead (popped i)) (equality xs)
  refine instantiate (paths extra) mem (renamed inst) ?_
  refine split (paths extra).toPaths (u := rawMem i) (v := rep) (here xs _ _) ?_ ?_
  · exact close (paths extra).toPaths (later _ (later _ (here xs _ _))) (here xs _ _)
  · have len : Length (memberCtx i) 3 := .more (.more (.more .nil))
    have sub : Proof Δ (Sub xs t 4 h) :=
      add (here xs _ _) (copy len (fun _ z => later _ (later _ z)))
    exact explicitKeep (book extra 4 (by decide) (by decide)) sub
      (close (paths extra).toPaths (later _ (later _ (here xs _ _))) (here xs _ _))

def fromMember (extra : Program 3) (i : Nat)
    (raw : Proof Δ (Has xs g (rawMem i))) (eq : Proof Δ (Has xs g rep))
    (bad : Proof Δ (Has xs g (negative i))) :
    Proof Δ (Checked (checker extra) xs (Source.weakenP (reject i) g) g) :=
  keep (paths extra).keep (add raw (add eq (add bad (done xs g)))) (rejectProof extra xs i)

end TreeScan.Witness

end TimeTravelZF.Aux.Replay.Numeric.Internal
