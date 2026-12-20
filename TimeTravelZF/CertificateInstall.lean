import TimeTravelZF.CertificateGoal

/-! Internal proof assembly for the numerical arithmetic checker. The
index of a rule is fixed, while width, hypotheses, conclusion, and
premise certificates can be free arithmetic variables. -/
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Assembly
open Program Stopping PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n : Nat} {Δ : List (Formula n)}
variable {w g a b p q x y z : Term n} {j : Nat} {s t : Program 2}

def well (w a : Term n) := Formula.eq (.binary Sentence.valid a w) .one
def envOk (w g : Term n) := Formula.eq (.binary Context.valid g w) .one
def checked (p w g a : Term n) :=
  Formula.eq (.unary (course Base.proofStep) p) (seq w g a)
def row (w g a : Term n) (j : Nat) (d : Term n) := cons (seq w g a) (cons (.numeral j) d)
def atRow (s : Program 2) (p : Term n) := slots p (.unary (table s) p)
def reads (s t : Program 2) (p x : Term n) := Formula.eq (.app t (atRow s p)) x

def root (s : Program 2) (p : Term n) : Proof Δ (reads s Base.current p p) :=
  .equation (.proj 0 (atRow s p))
def tableAt (s : Program 2) (p : Term n) :
    Proof Δ (reads s (.proj 1) p (.unary (table s) p)) :=
  .equation (.proj 1 (atRow s p))

def headerAt (s : Program 2) (w g a : Term n) (j : Nat) (d : Term n) :
    Proof Δ (reads s Base.header (row w g a j d) (seq w g a)) :=
  MP.left (root s _)
def widthAt (s : Program 2) (w g a : Term n) (j : Nat) (d : Term n) :
    Proof Δ (reads s Base.width (row w g a j d) w) :=
  MP.left (headerAt s w g a j d)
def ctxAt (s : Program 2) (w g a : Term n) (j : Nat) (d : Term n) :
    Proof Δ (reads s Base.ctx (row w g a j d) g) :=
  MP.left (MP.right (headerAt s w g a j d))
def goalAt (s : Program 2) (w g a : Term n) (j : Nat) (d : Term n) :
    Proof Δ (reads s Base.goal (row w g a j d) a) :=
  MP.right (MP.right (headerAt s w g a j d))
def tagAt (s : Program 2) (w g a : Term n) (j : Nat) (d : Term n) :
    Proof Δ (reads s Base.tag (row w g a j d) (.numeral j)) :=
  MP.left (MP.right (root s _))
def dataAt (s : Program 2) (w g a : Term n) (j : Nat) (d : Term n) :
    Proof Δ (reads s Base.data (row w g a j d) d) :=
  MP.right (MP.right (root s _))

def guarded {d : Term n} (env : Proof Δ (envOk w g)) (form : Proof Δ (well w a))
    (test : Proof Δ (reads (Base.guard t) t (row w g a j d) .one)) :
    Proof Δ (.eq (.unary (course (Base.guard t)) (row w g a j d)) (seq w g a)) := by
  let h := Base.guard t
  let p := row w g a j d
  let xs := atRow h p
  have i := root (Δ := Δ) h p
  have width := widthAt (Δ := Δ) h w g a j d
  have ctx := ctxAt (Δ := Δ) h w g a j d
  have goal := goalAt (Δ := Δ) h w g a j d
  have shape := binaryComp .nodeCode _ _ xs
    (binaryComp .nodeCode _ _ xs width (binaryComp .nodeCode _ _ xs ctx goal))
    (binaryComp .nodeCode _ _ xs (tagAt h w g a j d) (dataAt h w g a j d))
  have c := (binaryComp Context.valid _ _ xs ctx width).eqTrans env
  have f := (binaryComp Sentence.valid _ _ xs goal width).eqTrans form
  have one := constantAt (Δ := Δ) 1 xs
  exact (Unary.courseEq h p).eqTrans (matched i shape (matched c one (matched f one
    (matched test one (headerAt h w g a j d)))))

def miss {i : Nat} (e : j < i) (readTag : Proof Δ (reads s Base.tag p (.numeral j))) :
    Proof Δ (reads s (Base.expect Base.tag (constNat 2 i)) p .zero) := by
  let xs := atRow s p
  have u := subtract (Δ := Δ) j i
  have v := subtract (Δ := Δ) i j
  rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt e)] at u
  have hd : i - j = (i-j-1)+1 := by omega
  rw [hd] at v
  exact (gateEquation _ _ _ xs readTag (constantAt i xs)).eqTrans
    ((mapThree .ifZero u (.refl _) (.refl _)).eqTrans ((zeroBranch _ _).eqTrans
      ((mapThree .ifZero v (.refl _) (.refl _)).eqTrans (succBranch _ _ _))))

def dispatch (tests : Nat → Program 2) {k : Nat}
    (lt : j < k) (readTag : Proof Δ (reads s Base.tag p (.numeral j)))
    (ok : Proof Δ (reads s (tests j) p .one)) :
    Proof Δ (reads s (Base.dispatch k tests) p .one) := by
  induction k with
  | zero => exact False.elim (Nat.not_lt_zero _ lt)
  | succ k ih =>
    let xs := atRow s p
    rw [Base.dispatch]
    by_cases e : j = k
    · subst k
      have yes : Proof Δ (reads s (Base.expect Base.tag (constNat 2 j)) p .one) :=
        gateIntro readTag (constantAt j xs) (.refl _) (constantAt 1 xs)
      exact takeSucc _ _ _ xs yes ok
    · have l : j < k := by omega
      exact takeZero _ _ _ xs (miss l readTag) (ih l)

def install {d : Term n} (lt : j < 18) (env : Proof Δ (envOk w g)) (form : Proof Δ (well w a))
    (ok : Proof Δ (reads Base.proofStep (Base.tests j) (row w g a j d) .one)) :
    Proof Δ (checked (row w g a j d) w g a) :=
  guarded env form (dispatch Base.tests lt (tagAt _ w g a j d) ok)

def embedCode (p w g a : Term n) := cons .zero (cons (seq w g a) p)
def embed (L : HistoryInduction.Language) (ok : Proof Δ (checked p w g a)) :
    Proof Δ ((rules L).ok (embedCode p w g a) w g a) := by
  let x := cons (seq w g a) p
  let xs : Fin 1 → Term n := Fin.cases x Fin.elim0
  have i : Proof Δ (.eq (.app (.proj 0) xs) x) := .equation (.proj 0 xs)
  have r := (unaryComp (course Base.proofStep) _ xs (MP.right i)).eqTrans ok
  exact (rules L).leaf (x := x) (takeSucc (.proj 0) (.zero 1) _ xs
    (i.eqTrans (nodeEq _ _)) (matched (MP.left i) r (MP.left i)))

end TimeTravelZF.Arithmetic.Certificate.Assembly