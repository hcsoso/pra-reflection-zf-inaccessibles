import TimeTravelZF.LinkHistory

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace History

def consistent (book log : Term n) :=
  Formula.conj (.eq (size log) (size book)) (Entries.allAt inspect log (pair book log))

def empty : Proof Δ (consistent .zero .zero) :=
  .conjIntro (.refl _) (Entries.nil _ _)

def unpack (x : Term n) :
    let y := snd x
    let z := snd y
    let w := snd z
    let e := fst w
    Proof Δ (.eq (item (fst x) (fst y) (fst z) (fst e) (fst (snd e))
      (fst (snd (snd e))) (snd (snd (snd e))) (snd w)) x) := by
  let w := snd (snd (snd x))
  have endEq := (mapTwo .pairCode (Ledger.unpack (Δ := Δ) (fst w)) (.refl (snd w))).eqTrans
    (PairRange.allPairs _)
  have lift {a b : Term n} (eq : Proof Δ (.eq a (snd b))) : Proof Δ (.eq (pair (fst b) a) b) :=
    (mapTwo .pairCode (.refl _) eq).eqTrans (PairRange.allPairs _)
  exact lift (lift (lift endEq))

def preserve (b x : Term n) (old : Proof Δ (Entries.valid inspect (pair book log) t)) :
    Proof Δ (Entries.valid inspect (pair (snoc book b) (snoc log x)) t) := by
  have e := unpack (Δ := Δ) t
  have h := decode ((mapTwo inspect e (.refl (pair book log))).eqTrans old)
  exact (mapTwo inspect e.symmEq (.refl _)).eqTrans
    (encode _ _ (.conjIntro (Birth.keep b (.conjLeft h)) (Links.append x (.conjRight h))))

def store (orig ident u xs : Term n) (old : Proof Δ (consistent book log))
    (live : Proof Δ (availableNow log ctx a refs)) :
    Proof Δ (consistent (snoc book (Ledger.entry u ctx xs a))
      (snoc log (item (size log) orig ident u ctx xs a refs))) := by
  let b := Ledger.entry u ctx xs a
  let x := item (size log) orig ident u ctx xs a refs
  have len := Proof.conjLeft old
  have slot := (mapTwo Lists.lookup (.refl (snoc book b)) len).eqTrans (Birth.last book b)
  exact .conjIntro ((Birth.length _ _).eqTrans ((mapOne .succ len).eqTrans (Birth.length _ _).symmEq))
    (Entries.append (Entries.move (.conjRight old) (fun h => preserve b x h))
      (encode orig ident (.conjIntro slot (Links.append x live))))

def fetch (old : Proof Δ (consistent book log)) (hit : Proof Δ (pointsTo log (size log) f t r)) :
    Proof Δ (.conj (Ledger.refers book t (number r) (context r) (notes r))
      (availableNow log (context r) (notes r) (children r))) := by
  have info := decode (Entries.get (Proof.conjRight old) (Proof.conjLeft (Proof.conjRight hit)))
  exact .conjIntro (.conjLeft info)
    (promote (.conjRight info) (withinPrev (.conjLeft hit)))

end History

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
