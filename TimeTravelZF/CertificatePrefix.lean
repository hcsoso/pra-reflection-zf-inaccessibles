import TimeTravelZF.CertificateArityInvert

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Prefix
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Assembly
open Indexed (X W fetch scan)
variable {n : Nat} {Δ : List (Formula n)}
variable {w v z x y a b : Term n} {s f k : Program 2}


open Aux.Replay.Numeric.Internal.Script.Scan (nonzeroTerm liveEq needLive passLive)
variable (p : Program 2)
def advance := ifZero.apply₃ (p.apply₂ (.proj 0 : Program 3) (.proj 2)) (.zero 3) (.proj 1)
def before := Program.recNat (constNat 1 1) (advance p)
def holds (i m : Term n) := nonzeroTerm (.binary p i m)
def below (i m : Term n) := holds (before p) i m

def start (m : Term n) : Proof Δ (below p .zero m) :=
  liveEq ((recBase m (constNat 1 1) (advance p)).eqTrans
    (constantAt 1 (Fin.cases m Fin.elim0))).symmEq (.succNotZero _)

def expand (i m : Term n) : Proof Δ (.eq (.binary (before p) (.unary .succ i) m)
    (.ternary .ifZero (.binary p i m) .zero (.binary (before p) i m))) := by
  let xs : Fin 3 → Term n := Fin.cases i (Fin.cases (.binary (before p) i m) (Fin.cases m Fin.elim0))
  exact (recStep i m (constNat 1 1) (advance p)).eqTrans
    (ternaryComp .ifZero _ (.zero 3) (.proj 1) xs
      (binaryComp p (.proj 0) (.proj 2) xs (.equation (.proj 0 xs)) (.equation (.proj 2 xs)))
      (.equation (.zero xs)) (.equation (.proj 1 xs)))

def append (h : Proof Δ (below p x w)) (v : Proof Δ (holds p x w)) :
    Proof Δ (below p (.unary .succ x) w) :=
  liveEq ((expand p x w).eqTrans (passLive v)).symmEq h

def last (h : Proof Δ (below p (.unary .succ x) w)) : Proof Δ (holds p x w) :=
  needLive (liveEq (expand p x w) h)

def previous (h : Proof Δ (below p (.unary .succ x) w)) : Proof Δ (below p x w) :=
  liveEq ((expand p x w).eqTrans (passLive (last p h))) h

def truncate (x m d : Term n) :
    Proof Δ (.imp (below p (.binary .add x d) m) (below p x m)) := by
  let A : Formula (n+1) := .imp (below p (.binary .add (rise x) (.var 0)) (rise m))
    (below p (rise x) (rise m))
  have h : Proof Δ (.all A) := by
    refine .induction A (.imp (.imp (.eq _ _) .falsum) (.imp (.eq _ _) .falsum)) ?_ ?_
    · simp only [A,below,holds,nonzeroTerm,Formula.neg,Formula.instantiate,Formula.subst,
        Term.subst_binary,Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (liveEq (mapTwo (before p) (addZero x) (.refl m)) (.logical (.premise .zero)))
    · simp only [A,below,holds,nonzeroTerm,Formula.neg,atSuccessor,Formula.subst,
        Term.subst_binary,Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (.impIntro (.impElim (.logical (.premise (.succ .zero))) (previous p
        (liveEq (mapTwo (before p) (addSucc _ _) (.refl _)) (.logical (.premise .zero))))))
  simpa only [A,below,holds,nonzeroTerm,Formula.neg,Formula.instantiate,Formula.subst,
    Term.subst_binary,Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim d h

def get (h : Proof Δ (below p x w)) (lt : Proof Δ (lower x (.unary .succ y))) :
    Proof Δ (holds p y w) :=
  last p ((truncate p (.unary .succ y) w _).impElim
    (liveEq (mapTwo (before p) lt.symmEq (.refl _)) h))

def Step := ∀ {m : Nat} {Γ : List (Formula m)} {i t : Term m},
  Proof Γ (below p i t) → Proof Γ (holds p i t)

def run (r : Step p) (x m : Term n) : Proof Δ (holds p x m) := by
  let A := below p (.var 0) (rise m)
  have h : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) .falsum) ?_ ?_
    · simp only [A,below,holds,nonzeroTerm,Formula.neg,Formula.instantiate,Formula.subst,
        Term.subst_binary,Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact start p m
    · simp only [A,below,holds,nonzeroTerm,Formula.neg,atSuccessor,Formula.subst,
        Term.subst_binary,Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (append p (.logical (.premise .zero)) (r (.logical (.premise .zero))))
  apply r
  simpa only [A,below,holds,nonzeroTerm,Formula.neg,Formula.instantiate,Formula.subst,
    Term.subst_binary,Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim x h

end TimeTravelZF.Arithmetic.Certificate.Prefix