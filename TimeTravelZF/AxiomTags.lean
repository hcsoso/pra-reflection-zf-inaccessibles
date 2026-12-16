import TimeTravelZF.AxiomQuote

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Ax
open Script.Scan Lowering ZF.Bisimulation

abbrev UnaryBranches := Nat → Program 1

def pick (f : UnaryBranches) : Nat → Program 1 → Program 1
  | 0, _ => .zero 1
  | k+1, q => ifZero.apply₃ q (f 0) (pick (fun j => f (j+1)) k (pred.apply₁ q))

def selected (k : Nat) (f : UnaryBranches) (q : Program 1) (xs : Fin 1 → Term n)
    {j : Nat} (lt : j < k) (e : Proof Δ (.eq (.app q xs) (.numeral j))) :
    Proof Δ (.eq (.app (pick f k q) xs) (.app (f j) xs)) := by
  induction k generalizing f q j with
  | zero => exact False.elim (Nat.not_lt_zero _ lt)
  | succ k ih =>
    cases j with
    | zero => exact takeZero _ _ _ xs e (.refl _)
    | succ j =>
      have d := (unaryComp .pred _ xs e).eqTrans (predSucc (.numeral j))
      exact takeSucc _ _ _ xs (i := .numeral j) e
        (ih (fun a => f (a+1)) _ (Nat.lt_of_succ_lt_succ lt) d)

/-- A positive result forces a branch in the finite list, including
when the tag is an open term. The default case is zero. -/
def byTag {R : Formula n} (k : Nat) (f : UnaryBranches) (q : Program 1)
    (xs : Fin 1 → Term n) (h : Proof Δ (nonzeroTerm (.app (pick f k q) xs)))
    (cases : ∀ j, j < k → Proof Δ (.imp (.eq (.app q xs) (.numeral j)) R)) :
    Proof Δ R := by
  induction k generalizing f q Δ with
  | zero => exact .absurd (.impElim h (.equation (.zero xs)))
  | succ k ih =>
    let P := Formula.eq (.app q xs) .zero
    have split : Proof Δ (.imp P.neg P.neg) := .impIntro (.logical (.premise .zero))
    refine casesOf (P := P) (Q := P.neg) split ?_ ?_
    · exact .impElim (PRA.under _ (cases 0 (Nat.zero_lt_succ _))) assumeEq
    · have pos : Proof (P.neg :: Δ) (.eq (.app q xs) (.unary .succ (.unary .pred (.app q xs)))) :=
        .impElim (zeroCases _) (.logical (.premise .zero))
      let tail := pick (fun j => f (j+1)) k (pred.apply₁ q)
      have e := takeSucc q (f 0) tail xs pos (.refl _)
      refine ih (fun j => f (j+1)) (pred.apply₁ q) (liveEq e (PRA.under _ h)) ?_
      intro j lt
      have d := unaryComp .pred q xs (Δ := P.neg :: Δ) (.refl _)
      refine .impIntro (.impElim (PRA.under _ (PRA.under _ (cases (j+1) (Nat.succ_lt_succ lt)))) ?_)
      exact (PRA.under _ pos).eqTrans (mapOne .succ
        ((PRA.under _ d.symmEq).eqTrans assumeEq))


def book : Nat → ZF.AxiomInstance
  | 0 => .extensionality
  | 1 => .empty
  | 2 => .pairing
  | 3 => .union
  | 4 => .powerSet
  | 5 => .infinity
  | 6 => .regularity
  | _ => .empty

theorem bookOk (j : Nat) : (book j).WellScoped := by
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _+7 => exact trivial

def payload := (rightCode.apply₁ pred).apply₁ (.proj 0 : Program 1)
def tag := (leftCode.apply₁ pred).apply₁ (.proj 0 : Program 1)

def schema (f : Program 1) (extra : Nat) :=
  let k := leftCode.apply₁ payload
  let e := rightCode.apply₁ payload
  let limit := add.apply₂ k (constNat 1 extra)
  ifZero.apply₃ (scopedZF.apply₂ limit e) (.zero 1) (closeCode.apply₂ k (f.apply₁ e))

def fixedP (j : Nat) := ifZero.apply₃ payload (fixedZF 1 (book j).formula) (.zero 1)
def branch (j : Nat) : Program 1 :=
  if j < 7 then fixedP j else if j = 7 then schema separationCode 1 else schema replacementCode 2

def xs (p : Term n) : Fin 1 → Term n := Fin.cases p Fin.elim0

def openCode (p : Term n) :
    Proof Δ (.eq (.unary axiomCode p) (.ternary .ifZero p .zero (.app (pick branch 9 tag) (xs p)))) :=
  ternaryComp .ifZero (.proj 0) (.zero 1) (pick branch 9 tag) (xs p)
    (.equation (.proj 0 (xs p))) (.equation (.zero (xs p))) (.refl _)

def tagEq (p : Term n) : Proof Δ (.eq (.app tag (xs p)) (hd p)) :=
  unaryComp tailP (.proj 0) (xs p) (.equation (.proj 0 (xs p))) |>.eqTrans
    (unaryComp .leftCode .pred (xs p) (.refl _))

def byAxiom {p : Term n} {R : Formula n} (h : Proof Δ (nonzeroTerm (.unary axiomCode p)))
    (cases : ∀ j, j < 9 → Proof Δ (.imp (.eq p (tagTerm j (tl p))) R)) : Proof Δ R := by
  have v := liveEq (openCode p) h
  have nz := needLive v
  refine byTag 9 branch tag (xs p) (liveEq (passLive nz) v) ?_
  intro j lt
  let E := Formula.eq (.app tag (xs p)) (.numeral j)
  have eq := (tagEq (Δ := E :: Δ) p).symmEq.eqTrans (assumeEq : Proof (E :: Δ) E)
  have e := (PairRange.nonempty (PRA.under E nz)).symmEq.eqTrans (mapTwo .nodeCode eq (.refl _))
  exact .impIntro (.impElim (PRA.under _ (cases j lt)) e)

def atTag (j : Nat) (lt : j < 9) (u : Term n) :
    Proof Δ (.eq (.unary axiomCode (tagTerm j u)) (.app (branch j) (xs (tagTerm j u)))) := by
  have e := (tagEq (Δ := Δ) (tagTerm j u)).eqTrans (headEq _ _)
  exact (openCode _).eqTrans ((passLive (nodeLive _ _)).eqTrans
    (selected 9 branch tag _ lt e))

def fixedEqn (j : Nat) (lt : j < 7) {u : Term n}
    (h : Proof Δ (nonzeroTerm (.unary axiomCode (tagTerm j u)))) :
    Proof Δ (.eq (.unary axiomCode (tagTerm j u)) (syntaxTerm (book j).formula)) := by
  have e := atTag (Δ := Δ) j (by omega) u
  rw [branch,ite_eq_left lt] at e
  let v := xs (tagTerm j u)
  have a := e.eqTrans (ternaryComp .ifZero payload _ (.zero 1) v (.refl _)
    (Rename.fixedSyntax v (book j).formula) (.equation (.zero v)))
  exact a.eqTrans ((mapThree .ifZero (needZero (liveEq a h)) (.refl _) (.refl _)).eqTrans
    (zeroBranch _ _))

end TreeScan.Ax
end TimeTravelZF.Aux.Replay.Numeric.Internal
