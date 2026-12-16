import TimeTravelZF.FundReturn

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Denials
open Script.Scan Anchor Lowering Exit Reindex Placement Funding
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg ctx f batch out past pivot : Term n}

/-- The dot list may be archived. Page lookups still use the current archive. -/
def held (N ar ds y t i b c past pivot f : Term n) :=
  Formula.conj (Travel.slot ds y b) (.conj (Travel.slot ds t c)
    (.conj (.eq (fst b) .one) (.conj (.eq (fst c) .one)
    (.conj (.eq (size (history b)) i) (.conj (.eq (history c) (snoc (history b) y))
    (.conj (Travel.slot ar (stamp c) past) (.conj (Travel.slot (fst past) i pivot)
    (.conj (.eq (credit pivot) N) (Internal.lower (credit b) (required f))))))))))

def pack (h : Reserve Δ N s y t i b c past pivot (required f)) :
    Proof Δ (held N (fst s) (dots s) y t i b c past pivot f) :=
  .conjIntro h.live.key (.conjIntro h.live.mark
    (.conjIntro h.live.shape.keyRoof (.conjIntro h.live.shape.markRoof
    (.conjIntro h.live.shape.length (.conjIntro h.live.shape.last
    (.conjIntro h.page (.conjIntro h.origin (.conjIntro h.full h.creditBound))))))))

variable {ar ds : Term n}

def unpack (h : Proof Δ (held N (fst s) (dots s) y t i b c past pivot f)) :
    Reserve Δ N s y t i b c past pivot (required f) := by
  have a := Proof.conjRight h
  have m := Proof.conjRight a
  have n := Proof.conjRight m
  have o := Proof.conjRight n
  have p := Proof.conjRight o
  have q := Proof.conjRight p
  have r := Proof.conjRight q
  have z := Proof.conjRight r
  exact ⟨⟨.conjLeft h,.conjLeft a,⟨.conjLeft m,.conjLeft n,.conjLeft o,.conjLeft p⟩⟩,
    .conjLeft q,.conjLeft r,.conjLeft z,.conjRight z⟩

def rebase {ar' ds' : Term n} (h : Proof Δ (held N ar ds y t i b c past pivot f))
    (key : Proof Δ (Travel.slot ds y b) → Proof Δ (Travel.slot ds' y b))
    (mark : Proof Δ (Travel.slot ds t c) → Proof Δ (Travel.slot ds' t c))
    (page : Proof Δ (Travel.slot ar (stamp c) past) → Proof Δ (Travel.slot ar' (stamp c) past)) :
    Proof Δ (held N ar' ds' y t i b c past pivot f) := by
  have a := Proof.conjRight h
  have m := Proof.conjRight a
  have n := Proof.conjRight m
  have o := Proof.conjRight n
  have p := Proof.conjRight o
  have q := Proof.conjRight p
  exact .conjIntro (key (.conjLeft h)) (.conjIntro (mark (.conjLeft a))
    (.conjIntro (.conjLeft m) (.conjIntro (.conjLeft n) (.conjIntro (.conjLeft o)
    (.conjIntro (.conjLeft p) (.conjIntro (page (.conjLeft q)) (.conjRight q)))))))

def archivedDraw (x k : Term n) (h : Proof Δ (held N (fst s) ds y t i b c past pivot f)) :
    Proof Δ (held N (fst (Birth.output N s x k)) ds y t i b c past pivot f) :=
  rebase h id id (Birth.outputPage N x k)

def archivedTrip (a d u v j z : Term n) (h : Proof Δ (held N (fst s) ds y t i b c past pivot f)) :
    Proof Δ (held N (fst (result s a d u v j z)) ds y t i b c past pivot f) :=
  rebase h id id (fun e => (mapTwo Lists.lookup (pairFields.left _ _) (.refl _)).eqTrans e)

end TreeScan.Travel.Denials

end TimeTravelZF.Aux.Replay.Numeric.Internal
