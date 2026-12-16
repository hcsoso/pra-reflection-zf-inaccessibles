import TimeTravelZF.LinkBookSignature

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Signature
open Library.Encode Source.Quote
variable {q q' : Program 2} {a' b' : Term n}

def objects (A : F) (σ : Nat → Nat) :
    Proof Δ (compatible (val (form A)) (val (form (A.rename σ)))) := by
  cases A <;> simp only [F.rename,form]
  case eq => exact fixedAtom 0 (by decide) _ _
  case mem => exact fixedAtom 1 (by decide) _ _
  case prec => exact fixedAtom 2 (by decide) _ _
  case roof => exact fixedAtom 3 (by decide) _ _
  case bank => exact fixedAtom 4 (by decide) _ _
  case row => exact fixedAtom 5 (by decide) _ _
  case numEq => exact fixedAtom 6 (by decide) _ _
  case lt => exact fixedAtom 7 (by decide) _ _
  case neg A => exact fixedNeg (objects A σ)
  case conj A B => exact fixedJoin (objects A σ) (objects B σ)
  case ex A => exact fixedBind 10 (by decide) (objects A (ZF.up σ))
  case exN A => exact fixedBind 11 (by decide) (objects A σ)
termination_by structural A

def numbers (A : F) (σ : Nat → Num) :
    Proof Δ (compatible (val (form A)) (val (form (A.substN σ)))) := by
  cases A <;> simp only [F.substN,form]
  case eq => exact fixedAtom 0 (by decide) _ _
  case mem => exact fixedAtom 1 (by decide) _ _
  case prec => exact fixedAtom 2 (by decide) _ _
  case roof => exact fixedAtom 3 (by decide) _ _
  case bank => exact fixedAtom 4 (by decide) _ _
  case row => exact fixedAtom 5 (by decide) _ _
  case numEq => exact fixedAtom 6 (by decide) _ _
  case lt => exact fixedAtom 7 (by decide) _ _
  case neg A => exact fixedNeg (numbers A σ)
  case conj A B => exact fixedJoin (numbers A σ) (numbers B σ)
  case ex A => exact fixedBind 10 (by decide) (numbers A σ)
  case exN A => exact fixedBind 11 (by decide) (numbers A (Aux.under σ))
termination_by structural A
end Signature

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
