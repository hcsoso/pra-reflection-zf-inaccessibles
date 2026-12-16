import TimeTravelZF.LinkCertRead

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Cert
def relabel (ef : Proof Δ (.eq f h)) (ex : Proof Δ (.eq x y))
    (ok : Proof Δ (valid s w f x c)) : Proof Δ (valid s w h y c) :=
  .conjIntro ((Proof.conjLeft ok).eqTrans (mapTwo .nodeCode
    (mapTwo .pairCode ef (mapTwo .pairCode ex (.refl _))) (.refl _))) (.conjRight ok)

def terminalTag (f : Term n) :=
  Formula.conj (Formula.eq (hd f) (.numeral 9)).neg
    (.conj (Formula.eq (hd f) (.numeral 10)).neg (Formula.eq (hd f) (.numeral 11)).neg)

def terminalOf (eq : Proof Δ (.eq (hd f) (hd h))) (ok : Proof Δ (terminalTag f)) :
    Proof Δ (terminalTag h) :=
  .conjIntro (.impIntro (.impElim (PRA.under _ (Proof.conjLeft ok)) ((PRA.under _ eq).eqTrans assumeEq)))
    (.conjIntro
      (.impIntro (.impElim (PRA.under _ (Proof.conjLeft (Proof.conjRight ok))) ((PRA.under _ eq).eqTrans assumeEq)))
      (.impIntro (.impElim (PRA.under _ (Proof.conjRight (Proof.conjRight ok))) ((PRA.under _ eq).eqTrans assumeEq))))

def leaf (data : Proof Δ (row Annotation.test s f x t))
    (link : Proof Δ (row Links.test w f t r))
    (other : Proof Δ (terminalTag f)) :
    Proof Δ (valid s w f x (node (header f x t r) .zero .zero)) :=
  make (.conjIntro data (.conjIntro link
    (.conjIntro (.impIntro (.absurd (.impElim (PRA.under _ (Proof.conjLeft other)) assumeEq)))
      (.conjIntro
        (.impIntro (.absurd (.impElim (PRA.under _ (Proof.conjLeft (Proof.conjRight other))) assumeEq)))
        (.impIntro (.absurd (.impElim (PRA.under _ (Proof.conjRight (Proof.conjRight other))) assumeEq)))))))

def denialLeaf (data : Proof Δ (row Annotation.test s (neg f) x t))
    (link : Proof Δ (row Links.test w (neg f) t r)) :
    Proof Δ (valid s w (neg f) x (node (header (neg f) x t r) .zero .zero)) :=
  leaf data link (.conjIntro (.impIntro (.impElim (Anchor.distinct 8 9 (by decide))
    ((headEq _ _).symmEq.eqTrans assumeEq)))
    (.conjIntro
      (.impIntro (.impElim (Anchor.distinct 8 10 (by decide)) ((headEq _ _).symmEq.eqTrans assumeEq)))
      (.impIntro (.impElim (Anchor.distinct 8 11 (by decide)) ((headEq _ _).symmEq.eqTrans assumeEq)))))

def pairTree (f h x y a b : Term n) :=
  node (header (tagTerm 9 (pair f h)) (evidencePair x y) .zero .zero) a b

def combine (left : Proof Δ (valid s (pair log k) f x a))
    (right : Proof Δ (valid s (pair log k) h y b)) :
    Proof Δ (valid s (pair log k) (tagTerm 9 (pair f h)) (evidencePair x y)
      (pairTree f h x y a b)) := by
  let F := tagTerm 9 (pair f h)
  let X := evidencePair x y
  have miss : Proof Δ (Formula.eq (hd F) (.numeral 8)).neg :=
    .impIntro (.impElim (Anchor.distinct 9 8 (by decide)) ((headEq _ _).symmEq.eqTrans assumeEq))
  have no : Proof Δ (Formula.eq F (neg (tl F))).neg := by
    refine .impIntro (.impElim (PRA.under _ miss) ?_)
    exact (mapOne .leftCode (mapOne .pred assumeEq)).eqTrans (headEq _ _)
  have link : Proof Δ (row Links.test (pair log k) F .zero .zero) :=
    Links.encode (.impIntro (.absurd (.impElim (PRA.under _ miss) assumeEq)))
  have form : Proof Δ (.eq (tl F) (pair f h)) := tailEq _ _
  have data : Proof Δ (.eq (tl X) (pair x y)) := tailEq _ _
  have L := relabel ((mapOne .leftCode form).eqTrans (pairFields.left _ _)).symmEq
    ((mapOne .leftCode data).eqTrans (pairFields.left _ _)).symmEq left
  have B := relabel ((mapOne .rightCode form).eqTrans (pairFields.right _ _)).symmEq
    ((mapOne .rightCode data).eqTrans (pairFields.right _ _)).symmEq right
  have rebuilt : Proof Δ (.eq X (evidencePair (fst (tl X)) (snd (tl X)))) :=
    mapTwo .nodeCode (.refl _) ((PairRange.allPairs (tl X)).eqTrans data).symmEq
  exact make (.conjIntro (Archive.other s X .zero no) (.conjIntro link
    (.conjIntro (.impIntro (PRA.under _ (.conjIntro rebuilt (.conjIntro (.conjLeft L)
      (.conjIntro (.conjLeft B) (.conjIntro (.conjRight L) (.conjRight B)))))))
      (.conjIntro
        (.impIntro (.absurd (.impElim (Anchor.distinct 9 10 (by decide))
          ((headEq _ _).symmEq.eqTrans assumeEq))))
        (.impIntro (.absurd (.impElim (Anchor.distinct 9 11 (by decide))
          ((headEq _ _).symmEq.eqTrans assumeEq))))))))

def split (ok : Proof Δ (valid s w (tagTerm 9 d) x c)) :
    Proof Δ (.conj (.eq x (evidencePair (fst (tl x)) (snd (tl x))))
      (.conj (valid s w (fst d) (fst (tl x)) (lhs c))
        (valid s w (snd d) (snd (tl x)) (rhs c)))) := by
  have h := Proof.impElim (Proof.conjLeft (Proof.conjRight (Proof.conjRight (read ok)))) (headEq _ _)
  have parts := Proof.conjRight h
  have rest := Proof.conjRight parts
  have both := Proof.conjRight rest
  have eq := tailEq (Δ := Δ) (.numeral 9) d
  exact .conjIntro (.conjLeft h) (.conjIntro
    (relabel (mapOne .leftCode eq) (.refl _) (.conjIntro (.conjLeft parts) (.conjLeft both)))
    (relabel (mapOne .rightCode eq) (.refl _) (.conjIntro (.conjLeft rest) (.conjRight both))))
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
