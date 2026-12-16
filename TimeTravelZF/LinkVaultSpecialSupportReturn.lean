import TimeTravelZF.LinkVaultSpecialSupportStored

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
def changeMarked (e : Proof Δ (.eq w u)) (h : Proof Δ (stored N g u v k b past)) :
    Proof Δ (stored N g w v k b past) := by
  have ds := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight h)))
  have eq := mapOne .leftCode e
  exact .conjIntro (.conjLeft h) (.conjIntro (.conjLeft (.conjRight h))
    (.conjIntro (.conjLeft (.conjRight (.conjRight h)))
    (.conjIntro (.conjLeft (.conjRight (.conjRight (.conjRight h))))
    (.conjIntro ((mapTwo Lists.lookup eq (.refl _)).eqTrans (.conjLeft ds))
    (.conjIntro ((mapTwo Lists.lookup eq (.refl _)).eqTrans (.conjLeft (.conjRight ds)))
      ((mapTwo Lists.lookup eq (.refl _)).eqTrans (.conjRight (.conjRight ds))))))))

def pageEq (y z j a d u v pc l w xs : Term n) :
    Proof Δ (.eq (Annotation.page (Annotation.encode y z j a d u v pc l w xs)) u) := by
  have e := Proof.refl (Δ := Δ) (Annotation.encode y z j a d u v pc l w xs)
  exact Annotation.head (Annotation.tail (Annotation.tail (Annotation.tail
    (Annotation.tail (Annotation.tail e)))))

def forNote (w : Term n) (h : Proof Δ (stored N g (marked N s x) v k b past)) :
    Proof Δ (stored N g (Annotation.page (Mixed.note N s x w)) v k b past) :=
  changeMarked (pageEq _ _ _ _ _ _ _ _ _ _ _) h

def moveStored (a d : Term n) (h : Proof Δ (stored N g (Annotation.page t) v k b past)) :
    Proof Δ (stored N g (Annotation.page (moved a d t)) v k b past) :=
  changeMarked (pageEq _ _ _ _ _ _ _ _ _ _ _) h

def resume (h : Proof Δ (stored N (fst s) (Annotation.page t) v k b past)) :
    Evidence Δ N (Mixed.boardFor s t) v k b past :=
  restore _ _ _ _ _ h

def insertionRows (N s x y w frame : Term n) :
    let u := post N s x .zero
    let z := post N u y .zero
    let pages := fst (post N z y .zero)
    let v := plus (count s) .one
    let k := plus (clock s) .one
    let q := insertionPage N s x
    Proof Δ (.conj (stored N pages (Annotation.page (Mixed.note N u y w)) v k .zero q)
      (stored N pages (Annotation.page (Mixed.note N z y frame)) v k .zero q)) := by
  have ev := insertion (Δ := Δ) N s x
  exact .conjIntro (forNote w (drawStored y (.numeral 2) (ev.save y)))
    (forNote frame ((ev.draw y (.numeral 2)).save y))

def collectionRow (N s x w : Term n) :
    let u := output N s x (.numeral 4)
    Proof Δ (stored N (fst (post N u x .zero)) (Annotation.page (Mixed.note N u x w))
      (plus (count s) (.numeral 5)) (plus (clock s) (.numeral 5)) .one (collectionPage N s x)) :=
  forNote w ((collection N s x).save x)
end Support
end Special
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
