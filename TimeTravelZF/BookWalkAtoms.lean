import TimeTravelZF.BookWalk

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
def result (src : Bool) (a r u : Term n) :=
  Term.binary (op src) a (.binary .pairCode (Rename.depth u r) (.unary .rightCode u))

def atom (src : Bool) (i : Nat) (hi : i < 5) (a r u : Term n) :
    Proof Δ (.eq (entry src (tagTerm i a) r u) (tagTerm i .zero)) := by
  let ts := inputs src (tagTerm i a) r u
  have t := head (Δ := Δ) src i a r u
  refine (courseEquation (step src) _ u).eqTrans ?_
  unfold step
  refine binaryComp .nodeCode _ _ ts t ?_
  have key : i + (4-i+1) = 5 := by omega
  rw [← key]
  exact before i (4-i) _ t (numeralEquation ts 0)

def rowEq (src : Bool) (a r u : Term n)
    (e : Proof Δ (.eq (.app (row src) (inputs src (tagTerm 5 a) r u)) b)) :
    Proof Δ (.eq (entry src (tagTerm 5 a) r u) (tagTerm 5 (result src b r u))) := by
  let ts := inputs src (tagTerm 5 a) r u
  have t := head (Δ := Δ) src 5 a r u
  have out := binaryComp (op src) _ _ ts e (argument src _ r u)
  refine (courseEquation (step src) _ u).eqTrans ?_
  unfold step
  exact binaryComp .nodeCode _ _ ts t (skipLt 5 0 _ t (takeLt 5 _ t out))

def terms (src : Bool) (i : Nat) (hi : i = 6 ∨ i = 7) (a b r u : Term n) :
    Proof Δ (.eq (entry src (joinCode i a b) r u)
      (joinCode i (result src a r u) (result src b r u))) := by
  let ts := inputs src (joinCode i a b) r u
  have t := head (Δ := Δ) src i (.binary .pairCode a b) r u
  have e := data (Δ := Δ) src i (.binary .pairCode a b) r u
  have req := argument (Δ := Δ) src (joinCode i a b) r u
  have left := binaryComp (op src) _ _ ts
    ((unaryComp .leftCode _ ts e).eqTrans (pairFields.left _ _)) req
  have right := binaryComp (op src) _ _ ts
    ((unaryComp .rightCode _ ts e).eqTrans (pairFields.right _ _)) req
  have out := binaryComp .pairCode _ _ ts left right
  refine (courseEquation (step src) _ u).eqTrans ?_
  unfold step
  refine binaryComp .nodeCode _ _ ts t ?_
  by_cases h : i = 6
  · subst i; exact (skipLt 5 1 _ t (skipLt 6 0 _ t (before 6 1 _ t out)))
  · have hh := hi.resolve_left h
    subst i; exact (skipLt 5 2 _ t (skipLt 6 1 _ t (takeLt 7 _ t out)))
end Walk
end Partial
end TreeScan.Library

end TimeTravelZF.Aux.Replay.Numeric.Internal
