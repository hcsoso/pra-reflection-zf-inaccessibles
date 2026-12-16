import TimeTravelZF.BookWalkAtoms

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Library
open Script.Scan Lowering
variable {x g l r : Term n} {R : Formula n}
namespace Partial
open Source.Quote Library.Encode
variable {w a b c d : Term n} {k : Nat} {xs : Fin k → Term n} {p q : Program k}
namespace Walk
variable {f u v z : Term n} {ys : Fin 3 → Term n} {P Q : Program 3}
def at8 (src : Bool) (a r u : Term n) (room : Rename.Room Δ (tagTerm 8 a) r u) :
    Proof Δ (.eq (entry src (tagTerm 8 a) r u)
      (tagTerm 8 (entry src a r u))) := by
  let ts := inputs src (tagTerm 8 a) r u
  have t := head (Δ := Δ) src 8 a r u
  have out := read (data src 8 a r u) (rem src _ r u)
    (sameLevel room.fits (bodySmaller _ _))
  refine (courseEquation (step src) _ u).eqTrans ?_
  unfold step
  exact binaryComp .nodeCode _ _ ts t (skipLt 5 3 _ t (skipLt 6 2 _ t (skipLt 8 0 _ t (takeLt 8 _ t out))))

def at10 (src : Bool) (a r u : Term n) (room : Rename.Room Δ (tagTerm 10 a) r u) :
    Proof Δ (.eq (entry src (tagTerm 10 a) r u)
      (tagTerm 10 (entry src a r u))) := by
  let ts := inputs src (tagTerm 10 a) r u
  have t := head (Δ := Δ) src 10 a r u
  have out := read (data src 10 a r u) (rem src _ r u)
    (sameLevel room.fits (bodySmaller _ _))
  refine (courseEquation (step src) _ u).eqTrans ?_
  unfold step
  exact binaryComp .nodeCode _ _ ts t (skipLt 5 5 _ t (skipLt 6 4 _ t (skipLt 8 2 _ t (skipLt 9 1 _ t (skipLt 10 0 _ t (takeLt 10 _ t out))))))

def at11 (src : Bool) (a r u : Term n) (room : Rename.Room Δ (tagTerm 11 a) r u) :
    Proof Δ (.eq (entry src (tagTerm 11 a) r u)
      (tagTerm 11 (entry src a (.unary .pred r) u))) := by
  let ts := inputs src (tagTerm 11 a) r u
  have t := head (Δ := Δ) src 11 a r u
  have out := read (data src 11 a r u) (unaryComp .pred _ ts (rem src _ r u))
    (TreeScan.underBinder room.fits (bodySmaller _ _))
  refine (courseEquation (step src) _ u).eqTrans ?_
  unfold step
  exact binaryComp .nodeCode _ _ ts t (skipLt 5 6 _ t (skipLt 6 5 _ t (skipLt 8 3 _ t (skipLt 9 2 _ t (skipLt 10 1 _ t (skipLt 11 0 _ t out))))))

def at9 (src : Bool) (a b r u : Term n) (room : Rename.Room Δ (joinCode 9 a b) r u) :
    Proof Δ (.eq (entry src (joinCode 9 a b) r u)
      (joinCode 9 (entry src a r u) (entry src b r u))) := by
  let ts := inputs src (joinCode 9 a b) r u
  have t := head (Δ := Δ) src 9 (.binary .pairCode a b) r u
  have e := data (Δ := Δ) src 9 (.binary .pairCode a b) r u
  have left := read ((unaryComp .leftCode _ ts e).eqTrans (pairFields.left _ _))
    (rem src _ r u) (sameLevel room.fits (leftSmaller _ _ _))
  have right := read ((unaryComp .rightCode _ ts e).eqTrans (pairFields.right _ _))
    (rem src _ r u) (sameLevel room.fits (rightSmaller _ _ _))
  have out := binaryComp .pairCode _ _ ts left right
  refine (courseEquation (step src) _ u).eqTrans ?_
  unfold step
  exact binaryComp .nodeCode _ _ ts t (skipLt 5 4 _ t (skipLt 6 3 _ t (skipLt 8 1 _ t (skipLt 9 0 _ t (takeLt 9 _ t out)))))
end Walk
end Partial
end TreeScan.Library

end TimeTravelZF.Aux.Replay.Numeric.Internal
