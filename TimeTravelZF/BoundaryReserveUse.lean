import TimeTravelZF.BoundaryReserveMoves
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c : Term n}

variable {N p u v s t r m : Term n}
open Target (packed savedPage runBatch)
open Source (cell)

namespace Merge
variable {z w q : Term n}

open Sequence.Journey (addr)
variable {l o f h : Term n}

namespace Reserve
variable {A B C D E F L H J : Term n}

def tail (i t c C : Term n) :
    Proof Δ (.eq (.unary .rightCode (dot i .one t c C)) (pair .one (pair t (pair c C)))) :=
  pairFields.right _ _

def flag (i t c C : Term n) :
    Proof Δ (.eq (.unary Machine.Trip.flag (dot i .one t c C)) .one) := by
  let ys : Fin 1 → Term n := Fin.cases (dot i .one t c C) Fin.elim0
  exact Target.left (xs := ys) (f := .rightCode) (tail _ _ _ _)

def stamp (i t c C : Term n) :
    Proof Δ (.eq (Return.tick (dot i .one t c C)) t) := by
  let ys : Fin 1 → Term n := Fin.cases (dot i .one t c C) Fin.elim0
  exact Target.left (Target.right (xs := ys) (f := .rightCode) (tail _ _ _ _))

def amount (i t c C : Term n) :
    Proof Δ (.eq (Return.credit (dot i .one t c C)) c) := by
  let ys : Fin 1 → Term n := Fin.cases (dot i .one t c C) Fin.elim0
  exact Target.left (Target.right (Target.right (xs := ys) (f := .rightCode) (tail _ _ _ _)))

def entry (i t c : Term n) (hit : Proof Δ (slot C x y)) :
    Proof Δ (slot (Return.history (dot i .one t c C)) x y) := by
  let ys : Fin 1 → Term n := Fin.cases (dot i .one t c C) Fin.elim0
  have hist := Target.right (Target.right (Target.right (xs := ys) (f := .rightCode)
    (tail (Δ := Δ) i t c C)))
  exact (mapTwo Lists.lookup hist (.refl _)).eqTrans hit

def answer (k : Nat) (N h g m o a r i p b j z c C D f s x y : Term n) :=
  let u := chargedBody g m o (.unary .succ a) r
  challengeResult k N p s b h g m o a r i j z (dot i .one (time k N h u i 2) c C)
    (dot i .one (time k N h u i 3) c D) x y f

def usePair (prev : Proof Δ (.eq (resultAt k N s) (.unary .succ (pair p b))))
    (paid : Proof Δ (nonzeroTerm N))
    (inv : Proof Δ (state k N h (chargedBody g m o (.unary .succ a) r) i E F p b j z c C D l f L))
    (live : Proof Δ (Internal.lower L .one))
    (he : Proof Δ (inBoard k (chargedBody g m o (.unary .succ a) r) E))
    (low : Proof Δ (Internal.lower i (level k (chargedBody g m o (.unary .succ a) r) E)))
    (hF : Proof Δ (inBoard k (chargedBody g m o (.unary .succ a) r) F))
    (hx : Proof Δ (inBoard k b x)) (hy : Proof Δ (inBoard k b y))
    (lt : Proof Δ (mem (down b) (pair x l)))
    (bound : Proof Δ (Internal.lower i (level k b y))) :
    Proof Δ (answer k N h g m o a r i p b j z c C D f s x y) := by
  have old := unpack inv
  exact challenge prev paid old.mark old.key old.marker (flag _ _ _ _)
    ((mapTwo Lists.lookup (.refl _) (stamp _ _ _ _)).eqTrans old.past)
    (entry _ _ _ old.seen)
    (liveEq (amount _ _ _ _).symmEq (positiveOf (extendBound old.credit live)))
    old.selfLink ((Return.tickEq _ _ _ _ _).eqTrans (stamp _ _ _ _).symmEq)
    he low hF hx old.hl hy old.hf lt bound (entry _ _ _ old.domain) (entry _ _ _ old.graph)

end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
