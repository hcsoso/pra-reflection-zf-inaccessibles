import TimeTravelZF.TripAgreementTrackLift

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace Track
open Inputs Inputs.Archive Inputs.Archive.Links Inputs.Archive.Links.Cert
open Inputs.Archive.Links.Cert.Vault.Special
open Inputs.Archive.Links.Cert.Vault.Special.Support (clock)
open Inputs.Archive.Links.Cert.Vault.Special.Support.Check (header)
open Inputs.Archive.Links.Cert.Vault.Special.Support.Check.Origin
open Funding (required)
variable {log book vault shelf labels key : Term n}

open Exit Reindex Lowering Placement Funding Annotation
namespace Batch
variable {ctx xs ann refs ms tag : Term n}

namespace Numerical
open ObjectWalk
open Vault.Dynamic (reveal)
open Vault.Dynamic.Project (splitPair)
open Library.Encode Source.Quote

/-- A numerical substitution may change the code and the allowance on
the right. The left allowance determines the current object depth. -/
def Preserves (Δ : List (Formula n)) (g h : Term n) :=
  ∀ ⦃f r t q u : Term n⦄, Proof Δ (Internal.lower r f) →
    Proof Δ (Internal.lower t g) → Proof Δ (Internal.lower q h) →
    Proof Δ (ObjectWalk.check f r g t u) → Proof Δ (ObjectWalk.check f r h q u)

def replace (ef : Proof Δ (.eq f a)) (eg : Proof Δ (.eq g b))
    (old : Proof Δ (ObjectWalk.check f r g t u)) : Proof Δ (ObjectWalk.check a r b t u) :=
  (mapTwo (paramCourse ObjectWalk.step) (mapTwo .pairCode
    (mapTwo .pairCode ef.symmEq (.refl _)) (mapTwo .pairCode eg.symmEq (.refl _))) (.refl _)).eqTrans old

def quoted (eg : Proof Δ (.eq g a)) (eh : Proof Δ (.eq h b)) (child : Preserves Δ a b) :
    Preserves Δ g h := by
  intro f r t q u L R S old
  exact replace (.refl _) eh.symmEq (child L (replaceBound (.refl _) eg R)
    (replaceBound (.refl _) eh S) (replace (.refl _) eg old))

def unchanged (j : Nat) (lt : j < 8) (P : Program 2) :
    Preserves (n := n) Δ (val (fixed j P)) (val (fixed j P)) := by
  have e := Library.Encode.tag (Δ := Δ) j (ident P)
  refine quoted e e ?_
  intro f r t q u L R S old
  have info := expose old
  exact ObjectWalk.leaf ((Proof.conjLeft info).eqTrans (headEq _ _)) (headEq _ _) lt
    (.conjLeft (.conjRight (.conjRight info)))

def numericAtom (j : Nat) (lo : 5 < j) (hi : j < 8) (P Q : Program 2) :
    Preserves Δ (val (fixed j P)) (val (fixed j Q)) := by
  refine quoted (Library.Encode.tag j (ident P)) (Library.Encode.tag j (ident Q)) ?_
  intro f r t q u L R S old
  have tagF := (Proof.conjLeft (expose old)).eqTrans (headEq (.numeral j) (val P))
  exact ObjectWalk.leaf tagF (headEq _ _) hi (noAtoms _ _ _ tagF lo)

def rowAtom (P Q B : Program 2) :
    Preserves Δ (val (fixed 5 (mk P B))) (val (fixed 5 (mk Q B))) := by
  refine quoted (Library.Encode.tag 5 (Library.Encode.join (ident P) (ident B)))
    (Library.Encode.tag 5 (Library.Encode.join (ident Q) (ident B))) ?_
  intro f r t q u L R S old
  have eq := splitPair (j := 4) ((Proof.conjLeft (expose old)).eqTrans (headEq _ _))
  exact replace eq.symmEq (.refl _) (makeRow _ _ _ (ObjectWalk.readRow (replace eq (.refl _) old)))

end Numerical
end Batch
end Track

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
