import TimeTravelZF.FusionMatrices

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Witness
open Script.Scan ZF.Bisimulation Rename Lowering
open Source.Schema (selectP relationP)
open Transfer (atMap)

variable {a b x y d r k : Term n} {s : Program 2} {c j : Nat}

/-- A target subformula may be visited with the allowance of a larger
formula. Only the depth and the saved argument are prescribed. -/
def Moves (Δ : List (Formula n)) (s : Program 2) (c j : Nat) (a b : Term n) :=
  ∀ {r k : Term n}, Room Δ a r k → Proof Δ (.eq (depth k r) (.numeral c)) →
    Proof Δ (.eq (.unary .rightCode k) (.numeral j)) → Proof Δ (.eq (Target.entry s a r k) b)

def change (l : Proof Δ (.eq a x)) (u : Proof Δ (.eq b y)) (h : Moves Δ s c j x y) :
    Moves Δ s c j a b := by
  intro r k room lev dat
  exact (Sync.rewriteTarget s r k l).eqTrans ((h (room.change l) lev dat).eqTrans u.symmEq)

def neg (h : Moves Δ s c j a b) : Moves Δ s c j (tagTerm 8 a) (tagTerm 8 b) := by
  intro r k room lev dat
  exact (Target.atNeg s a r k room.fits).eqTrans
    (mapTwo .nodeCode (.refl _) (h (room.below (bodySmaller _ _)) lev dat))

def conj (l : Moves Δ s c j a b) (u : Moves Δ s c j x y) :
    Moves Δ s c j (targetJoin a x) (targetJoin b y) := by
  intro r k room lev dat
  exact (Target.atJoin s a x r k room.fits).eqTrans (mapTwo .nodeCode (.refl _)
    (mapTwo .pairCode (l (room.below (leftSmaller _ _ _)) lev dat)
      (u (room.below (rightSmaller _ _ _)) lev dat)))

def ex (h : Moves Δ s (c+1) j a b) : Moves Δ s c j (tagTerm 10 a) (tagTerm 10 b) := by
  intro r k room lev dat
  have lt := bodySmaller (Δ := Δ) (.numeral 10) a
  exact (Target.atExists s a r k room.fits).eqTrans (mapTwo .nodeCode (.refl _)
    (h (room.bind lt) ((room.deeper lt).eqTrans (mapOne .succ lev)) dat))

def renamed (h : Moves Δ s 0 j a b) :
    Proof Δ (.eq (.binary (Commute.targetRename s) a (.numeral j)) b) := by
  let v := Term.numeral (n := n) j
  exact (Commute.launch s a v).eqTrans (h (initial a v)
    ((mapTwo .sub (pairFields.left a v) (.refl a)).eqTrans (diffSelf _)) (pairFields.right _ _))

def lifted (h : Moves Δ liftIndex 0 0 a b) : Proof Δ (.eq (.unary Commute.targetLift a) b) := by
  let xs : Fin 1 → Term n := Fin.cases a Fin.elim0
  exact (binaryComp (Commute.targetRename liftIndex) (.proj 0) (.zero 1) xs
    (.equation (.proj 0 xs)) (.equation (.zero xs))).eqTrans (renamed h)

def fuse (f : Fusion.Scheme) {m : Nat} (bound : Raise.Bound f.first m)
    (sc : Proof Δ (fitsAt d a)) :
    Moves Δ f.second f.offset f.arg (rendered (atMap f.first a)) (rendered (atMap f.direct a)) := by
  intro r k room lev dat
  let z := atMap f.first a
  let cap := Term.binary .add z (.numeral f.offset)
  let env := Rename.key cap (.numeral f.arg)
  have limit : Proof Δ (.eq (.unary .leftCode env) cap) := pairFields.left _ _
  have src : Room Δ z z env :=
    ⟨withinSelf _, replaceBound limit.symmEq (.refl _) (fitOfGap (Proof.refl cap))⟩
  have level := (mapTwo .sub limit (.refl z)).eqTrans (cancelFirst _ _)
  have data : Proof Δ (.eq (.unary .rightCode env) (.numeral f.arg)) := pairFields.right _ _
  have sync : Sync Δ z z env r k :=
    ⟨src,room,level.eqTrans lev.symmEq,data.eqTrans dat.symmEq⟩
  exact (Commute.uniform f.second sync (Raise.scope bound .zero sc)).symmEq.eqTrans
    (mapOne (Source.render templates) (Fusion.start f sc src level data))

end TreeScan.Witness

end TimeTravelZF.Aux.Replay.Numeric.Internal
