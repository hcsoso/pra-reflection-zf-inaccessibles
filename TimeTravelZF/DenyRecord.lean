import TimeTravelZF.DenyGrade

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Denials
open Script.Scan Anchor Lowering Exit Reindex Placement Funding
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg ctx f batch out past pivot : Term n}

def record (N p u j pc f l : Term n) :=
  Formula.conj (.eq (width u) (.unary .succ j))
    (.conj (Travel.slot (tableAt p) pc l)
    (.conj (part (tableAt p) (.unary .succ pc) l)
    (.conj (Internal.lower N (required f))
    (.conj (Internal.lower (fst (snd (snd u))) (cost l)) (Internal.lower N (demand l))))))

def makeRecord (row : Saved Δ N p u pc f l) (len : Proof Δ (.eq (width u) (.unary .succ j))) :
    Proof Δ (record N p u j pc f l) :=
  .conjIntro len (.conjIntro row.lookup (.conjIntro row.here (.conjIntro row.grade
    (.conjIntro row.localBound row.globalBound))))

def rowOf (h : Proof Δ (record N p u j pc f l)) : Saved Δ N p u pc f l := by
  have q := Proof.conjRight h
  have r := Proof.conjRight q
  have z := Proof.conjRight r
  have b := Proof.conjRight z
  exact ⟨.conjLeft q,.conjLeft r,.conjLeft z,.conjLeft b,.conjRight b⟩

def usable (N p s y t i b c past pivot pc f l : Term n) :=
  Formula.conj (record N p past i pc f l) (live N s y t i b c past pivot f)

def frozen (N p s u y t i b c past pivot pc f l : Term n) :=
  Formula.conj (record N p past i pc f l) (held N (fst s) (fst u) y t i b c past pivot f)

def store (g : Term n) (h : Proof Δ (usable N p s y t i b c past pivot pc f l)) :
    Proof Δ (frozen N p (Exit.dst N s g) (Exit.page N s g) y t i b c past pivot pc f l) :=
  .conjIntro (.conjLeft h) (freeze g (.conjLeft (.conjRight h)))

def waitDraw (x k : Term n) (h : Proof Δ (frozen N p s u y t i b c past pivot pc f l)) :
    Proof Δ (frozen N p (Birth.output N s x k) u y t i b c past pivot pc f l) :=
  .conjIntro (.conjLeft h) (archivedDraw x k (.conjRight h))

def waitTrip (a d v w j z : Term n) (h : Proof Δ (frozen N p s u y t i b c past pivot pc f l)) :
    Proof Δ (frozen N p (result s a d v w j z) u y t i b c past pivot pc f l) :=
  .conjIntro (.conjLeft h) (archivedTrip a d v w j z (.conjRight h))

def recover (a d v j z : Term n) (h : Proof Δ (frozen N p s u y t i b c past pivot pc f l)) :
    Proof Δ (usable N p (result s a d u v j z) y t i b c past pivot pc f l) :=
  .conjIntro (.conjLeft h) (restore a d v j z (.conjRight h))

def advance (x k : Term n) (h : Proof Δ (usable N p s y t i b c past pivot pc f l)) :
    Proof Δ (usable N p (Birth.output N s x (.unary .succ k)) y t i b c past pivot pc f l) := by
  have res := unpack (Proof.conjLeft (Proof.conjRight h))
  exact .conjIntro (.conjLeft h) (.conjIntro (pack (Birth.preserve x _ res))
    (Birth.later x k res (positive f)).identified)

variable {test : Program 4}

def issue (old : Funding.Ready Δ test p i g s (cutCell f ctx l r) pc w xs) :
    let N := (source test).budget p
    let q := Exit.start N s g
    let m := Birth.count q
    Proof Δ (usable N p (Exit.dst N s g) m (.unary .succ m) m (Birth.fresh N q)
      (Birth.mark N q) (Exit.page N s g) (Birth.fresh N q) pc f l) := by
  let N := (source test).budget p
  have row := old.save
  have res := Birth.drawReserve (Δ := Δ) N s (index s g) .zero
  have ref := (Birth.drawReturn s (index s g) .zero (extendBound row.grade (positive f))).identified
  exact .conjIntro (makeRecord row (Birth.countNext N (Exit.start N s g) .zero))
    (.conjIntro (pack ⟨res.live,res.page,res.origin,res.full,extendBound res.creditBound row.grade⟩) ref)

end TreeScan.Travel.Denials

end TimeTravelZF.Aux.Replay.Numeric.Internal
