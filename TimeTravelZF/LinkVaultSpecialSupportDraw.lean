import TimeTravelZF.LinkVaultSpecialSupportPage

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Cert
namespace Vault
variable {vault ident : Term n}
namespace Special
variable {frame deps kind key : Term n}
namespace Support
open Birth
def insertionBase (N s x : Term n) := baseAt N (startPair N s x (.numeral 2)) .one
def insertionPage (N s x : Term n) := pastAt N (insStart N s x) (insertionBase N s x)
def collectionPage (N s x : Term n) := pastAt N (colStart N s x) .zero

def insertionEnd (N s x : Term n) :
    Proof Δ (.eq (output N s x (.numeral 2))
      (finishAt N (insStart N s x) (insertionBase N s x))) := by
  have eq := (loopZero (Δ := Δ) N (mid N s x (.numeral 2))).eqTrans
    (insNext N (startPair N s x (.numeral 2)) .one)
  exact (Birth.finish _ _ .zero).eqTrans (mapThree Program.birth (.refl _)
    (mapThree Program.birth (.refl _) eq (.refl _)) (.refl _))

def collectionEnd (N s x : Term n) :
    Proof Δ (.eq (output N s x (.numeral 4)) (finishAt N (colStart N s x) .zero)) :=
  (Birth.finish _ _ (.numeral 2)).eqTrans (mapThree Program.birth (.refl _)
    (mapThree Program.birth (.refl _) (loopNext _ _ .one) (.refl _)) (.refl _))

def insertion (N s x : Term n) :
    Evidence Δ N (output N s x (.numeral 2))
      (plus (count s) .one) (plus (clock s) .one) .zero (insertionPage N s x) :=
  ((insertAt N s x (.numeral 2) 1).triple (t := insertionBase N s x) N
    (succBranch _ _ _)).change (insertionEnd _ _ _)

def collection (N s x : Term n) :
    Evidence Δ N (output N s x (.numeral 4))
      (plus (count s) (.numeral 5)) (plus (clock s) (.numeral 5)) .one (collectionPage N s x) :=
  ((colAt N s x).triple (t := .zero) N (zeroBranch _ _)).change (collectionEnd _ _ _)

def afterInsertion (N s x y : Term n) :
    let u := post N s x .zero
    let v := post N u y .zero
    Evidence Δ N (post N v y .zero) (plus (count s) .one) (plus (clock s) .one) .zero
      (insertionPage N s x) :=
  ((insertion N s x).draw y (.numeral 2)).draw y (.numeral 2)

def afterCollection (N s x : Term n) :
    Evidence Δ N (post N (output N s x (.numeral 4)) x .zero)
      (plus (count s) (.numeral 5)) (plus (clock s) (.numeral 5)) .one (collectionPage N s x) :=
  (collection N s x).draw x (.numeral 2)
end Support
end Special
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
