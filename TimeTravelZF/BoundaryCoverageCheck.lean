import TimeTravelZF.BoundaryCoveragePages
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Sequence
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Travel.Birth Zero.PR
variable {n : Nat} {Δ : List (Formula n)} {N s t a b c p x y i j k : Term n} {rel : Program 3}
namespace Coverage
open Travel Travel.Inputs Travel.Inputs.Archive Travel.Agreement.ProofTree.Depth
variable {z d u v w m r l g : Term n}

def aligned (s t : Term n) := Formula.conj (saved (fst s) (fst t)) (board (snd s) (snd t))
def schema : Formula 2 := aligned (.var 0) (.var 1)
theorem free : QuantifierFree schema := .conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))
theorem inst (s t : Term n) :
    schema.subst (Fin.cases s (Fin.cases t Fin.elim0)) = aligned s t := by
  simp only [schema,aligned,saved,board,covers,earlier,Inputs.passes,Inputs.bad,Travel.size,
    View.marksOf,pair,fst,snd,Formula.subst,Term.subst_binary,Term.subst_unary,
    Term.subst_zero,Term.subst]
  all_goals rfl

def recorded := Test.code schema
def extra : Program 3 := recorded.apply₂ (pred.apply₁ (.proj 1)) (pred.apply₁ (.proj 2))
def check := andP View.check extra

def parts (N s t : Term n) :
    Test.Reflects (Fin.cases N (Fin.cases (.unary .succ s) (Fin.cases (.unary .succ t) Fin.elim0)))
      check (.conj (related View.check N s t) (aligned s t)) := by
  let xs : Fin 3 → Term n := Fin.cases N (Fin.cases (.unary .succ s)
    (Fin.cases (.unary .succ t) Fin.elim0))
  have e : ∀ {Γ : List (Formula n)}, Proof Γ (.eq (.app extra xs) (.binary recorded s t)) :=
    fun {_} => binaryComp recorded _ _ xs
      ((unaryComp .pred (.proj 1) xs (.equation (.proj 1 xs))).eqTrans (predSucc s))
      ((unaryComp .pred (.proj 2) xs (.equation (.proj 2 xs))).eqTrans (predSucc t))
  refine Test.both ⟨fun h => h,fun h => h⟩ ?_
  rw [← inst]
  exact ⟨fun h => e.eqTrans ((Test.correct _ free).give h),
    fun h => (Test.correct _ free).take (e.symmEq.eqTrans h)⟩

def join (view : Proof Δ (related View.check N s t)) (ok : Proof Δ (aligned s t)) :
    Proof Δ (related check N s t) := (parts N s t).give (.conjIntro view ok)

def split (h : Proof Δ (related check N s t)) :
    Proof Δ (related View.check N s t) × Proof Δ (saved (fst s) (fst t)) ×
    Proof Δ (covers (dots s) (Journey.currentMarks t)) := by
  have r := (parts N s t).take h
  exact ⟨.conjLeft r,.conjLeft (.conjRight r),.conjRight (.conjRight r)⟩

def marked (h : Proof Δ (related check N s t)) (key : Proof Δ (slot (dots s) x a))
    (next : Proof Δ (slot (dots s) z b)) (cmp : Proof Δ (companion x a b)) :
    Proof Δ (mem (Journey.currentMarks t) (pair x z)) :=
  readMark (split h).2.2 key next cmp

def pack (past : Proof Δ (saved a p)) (live : Proof Δ (board u v)) :
    Proof Δ (aligned (pair a u) (pair p v)) :=
  .conjIntro (moveSaved (pairFields.left _ _) (pairFields.left _ _) past)
    (moveBoard (pairFields.right _ _) (pairFields.right _ _) live)

def marks (d g m k : Term n) : Proof Δ (.eq (View.marksOf (Target.body d g m k)) m) :=
  (mapOne .leftCode ((mapOne .rightCode (pairFields.right _ _)).eqTrans
    (pairFields.right _ _))).eqTrans (pairFields.left _ _)

def packBoard (g c l k : Term n) (ok : Proof Δ (covers d m)) :
    Proof Δ (board (pair d g) (Target.body c l m k)) :=
  change (pairFields.left _ _) (marks _ _ _ _) ok

def start (N : Term n) :
    Proof Δ (linked check N (boards.pairing.first N) (boards.beginAt N)) := by
  have a : Proof Δ (board (Source.page0 N) (Target.emptyBody N)) :=
    packBoard _ _ _ _ (emptyBoard .zero)
  have b : Proof Δ (board (Source.page1 N) (Target.firstClosed N)) :=
    packBoard _ _ _ _ (first N)
  have c : Proof Δ (board (Source.now N) (Target.secondClosed N)) :=
    packBoard _ _ _ _ (second N)
  have ok : Proof Δ (aligned (Source.initial N) (Target.normalized N)) := pack (twoPages a b) c
  have e := Target.normalEq (Δ := Δ) N
  have goal : Proof Δ (aligned (Source.initial N) (Target.seeded N)) :=
    .conjIntro (moveSaved (.refl _) (mapOne .leftCode e) (.conjLeft ok))
      (moveBoard (.refl _) (mapOne .rightCode e) (.conjRight ok))
  exact startOfSeed (join (View.initial N) goal)

def payment (h : Proof Δ (related check N s t))
    (ctl : Proof Δ (.eq (Pay.payment N s x k) (pair c j))) :
    Proof Δ (related check N (prepared N s x k)
      (Pay.state s (fst t) (Journey.currentMarks t) c j)) := by
  have r := split h
  refine join (Pay.sharedRules.pay r.1 ctl) (.conjIntro
    (moveSaved (preparePages N s x k) (pairFields.left _ _) r.2.1) ?_)
  have e : Proof Δ (.eq (Journey.currentMarks (Pay.state s (fst t) (Journey.currentMarks t) c j))
      (Journey.currentMarks t)) :=
    (mapOne .leftCode (mapOne .rightCode (mapOne .rightCode (pairFields.right _ _)))).eqTrans
      (marks _ _ _ _)
  exact change (prepareDots N s x k) e r.2.2
end Coverage

end TimeTravelZF.Inaccessible.Deduction.Sequence
