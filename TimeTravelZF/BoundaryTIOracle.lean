import TimeTravelZF.BoundaryTIOracleTable
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Answers
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n m : Nat} {Δ : List (Formula n)} {xs : List (Term n)}
variable {A B : Signed.Formula} {q r : Term n}


def truth (A : Signed.Formula) (key : Term n) (xs : List (Term n)) :=
  lookup key (fun e => holds xs e.sign e.body) 0 (table A)

def outputs (xs : List (Term n)) (q : Term n) (e : Entry) :=
  reply (xs.map rise) (rise q) (.var 0) e.sign e.body

def next (A : Signed.Formula) (key : Term n) (xs : List (Term n)) (q : Term n) :=
  Formula.ex (lookup (rise key) (outputs xs q) 0 (table A))

def inject {e : Entry} {i : Nat} (loc : (table A)[i]? = some e)
    (ok : Proof Δ (holds xs e.sign e.body)) :
    Proof Δ (truth A (.numeral i) xs) := by
  refine includeRow (i := 0) loc ?_ ok
  rw [Nat.zero_add]
  exact .refl _

def project {e : Entry} {i : Nat} (loc : (table A)[i]? = some e)
    (ok : Proof Δ (truth A (.numeral i) xs)) : Proof Δ (holds xs e.sign e.body) := by
  refine readRow (i := 0) (P := fun a => holds xs a.sign a.body) loc ?_ ok
  rw [Nat.zero_add]
  exact .refl _

def negativeRoot (no : Proof Δ (NumberTerms.formula xs A).neg) :
    Proof Δ (truth A .one xs) := by
  have atRoot : (table A)[1]? = some ⟨false,A⟩ := by rw [table.eq_def]; rfl
  exact inject atRoot no

def liftLeft {V W : Formula (n+1)} {key : Term n} {i : Nat}
    (id₀ : Proof Δ (.eq key (.numeral i))) (one : Proof Δ (.ex V)) :
    Proof Δ (.ex (.imp (Formula.conj (.eq (rise key) (.numeral i)) V).neg W)) := by
  let P := Formula.eq key (.numeral i)
  let Q := Formula.ex V
  let R := Formula.imp (Formula.conj (.eq (rise key) (.numeral i)) V).neg W
  have use : Proof Δ (.imp P (.imp Q (.ex R))) := by
    refine .impIntro (.impIntro (.exElim (.logical (.premise .zero)) (.exIntro (.var 0) ?_)))
    change Proof _ (Countdown.lifted R |>.instantiate (.var 0))
    rw [Countdown.lifted,Formula.open_fresh]
    have eq : Proof (V :: (Q :: P :: Δ).map Formula.weaken) P.weaken :=
      .logical (.premise (.succ (.succ .zero)))
    have idx : Proof (V :: (Q :: P :: Δ).map Formula.weaken) (.eq (rise key) (.numeral i)) := by
      simpa only [P,Formula.weaken,Formula.rename,ZFReduction.Prefix.liftNum,rise] using eq
    exact .impIntro (.absurd (.impElim (.logical (.premise .zero))
      (.conjIntro (PRA.under _ idx) (.logical (.premise (.succ .zero))))))
  exact .impElim (.impElim use id₀) one

def liftRight {V W : Formula (n+1)} (h : Proof Δ (.ex W)) :
    Proof Δ (.ex (.imp V.neg W)) := by
  refine .exElim h (.exIntro (.var 0) ?_)
  rw [Formula.open_fresh]
  exact .impIntro (.logical (.premise (.succ .zero)))

def select (es : List Entry) (i : Nat) (key q : Term n) {Δ : List (Formula n)}
    (ok : Proof Δ (lookup key (fun e => holds xs e.sign e.body) i es)) :
    Proof Δ (.ex (lookup (rise key) (outputs xs q) i es)) := by
  cases es with
  | nil => exact .absurd ok
  | cons e es =>
    refine casesOf ok ?_ ?_
    · let P := Formula.conj (.eq key (.numeral i)) (holds xs e.sign e.body)
      have hit : Proof (P :: Δ) P := .logical (.premise .zero)
      exact liftLeft (.conjLeft hit) (answer q e.sign e.body (.conjRight hit))
    · exact liftRight (select es (i+1) key q (.logical (.premise .zero)))
termination_by structural es

def total (A : Signed.Formula) (key q : Term n) (xs : List (Term n)) :
    Proof Δ (.imp (truth A key xs) (next A key xs q)) :=
  .impIntro (select (table A) 0 key q (.logical (.premise .zero)))

end TimeTravelZF.Inaccessible.Induction.Answers
