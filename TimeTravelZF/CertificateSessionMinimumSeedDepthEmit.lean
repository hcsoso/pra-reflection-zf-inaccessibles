import TimeTravelZF.CertificateSessionMinimumSeedDepthCheck
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.SeedDescent.DepthFold
open Program PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Indexed (X W fetch scan)
open Translation (split lhsLt rhsLt)
open ClaimCode.Path.ArithmeticRead.Traverse (call callEq five)
variable {n : Nat} {Δ : List (Formula n)}
variable {m d x y z i t : Term n} {s f g : Program 2}
set_option maxHeartbeats 650000

open TreeScan.Travel.Inputs
open TreeScan.Travel (pair fst snd)
variable {u v p q : Term n}

def emit (b : Term 6) (x y p q : Term 5) :=
  Test.term (b.subst (six (.var 0) (.var 1) x y p q))

def emitEq (b : Term 6) (a c l r : Term 5) (σ : Fin 5 → Term n)
    (hx : Proof Δ (.eq (a.subst σ) x)) (hy : Proof Δ (.eq (c.subst σ) y))
    (hp : Proof Δ (.eq (l.subst σ) p)) (hq : Proof Δ (.eq (r.subst σ) q)) :
    Proof Δ (.eq (.app (emit b a c l r) σ) (b.subst (six (σ 0) (σ 1) x y p q))) := by
  let τ := six (.var 0) (.var 1) a c l r
  have h := Test.termEq (Δ := Δ) σ (b.subst τ)
  rw [PRA.Specialize.termComp] at h
  refine h.eqTrans ((Test.termEq _ b).symmEq.eqTrans
    ((Proof.replaceArgs (.refl _) ?_).eqTrans (Test.termEq _ b)))
  exact Fin.cases (.refl _) (Fin.cases (.refl _) (Fin.cases hx (Fin.cases hy
    (Fin.cases hp (Fin.cases hq (fun j => Fin.elim0 j))))))

def single (b : Term 6) := emit b (.var 2) (.var 2) (.var 3) (.var 4)
def double (b : Term 6) := emit b (fst (.var 2)) (snd (.var 2)) (.var 3) (.var 4)
def relation (b : Term 6) (s : Program 2) :=
  let a := fst (.var (n := 5) 2)
  let c := snd (.var (n := 5) 2)
  emit b a c (run s (.var 0) (.var 1) a) (run s (.var 0) (.var 1) c)
def inputAtom (b : Term 6) (s : Program 2) :=
  emit b (.var 2) (.var 2) (run s (.var 0) (.var 1) (.var 2)) (.var 2)

def runMove (s : Program 2) (m d : Term n) (h : Proof Δ (.eq x y)) :
    Proof Δ (.eq (run s m d x) (run s m d y)) :=
  mapTwo (scan s) (Descent.keyEq d h) (.refl _)

def singleEq (b : Term 6) (m d x p q : Term n) :
    Proof Δ (.eq (.app (single b) (five m d x p q)) (b.subst (six m d x x p q))) :=
  emitEq b _ _ _ _ _ (.refl _) (.refl _) (.refl _) (.refl _)

def doubleEq (b : Term 6) (m d x y p q : Term n) :
    Proof Δ (.eq (.app (double b) (five m d (pair x y) p q)) (b.subst (six m d x y p q))) :=
  by
    apply emitEq <;> try simp only [fst,snd,Term.subst_unary]
    · exact pairFields.left x y
    · exact pairFields.right x y
    · exact .refl _
    · exact .refl _

def relationEq (b : Term 6) (s : Program 2) (m d x y : Term n) :
    Proof Δ (.eq (.app (relation b s) (five m d (pair x y) (pair x y) (pair x y)))
      (b.subst (six m d x y (run s m d x) (run s m d y)))) :=
  by
    apply emitEq <;> try simp only [runSub,fst,snd,Term.subst_unary]
    · exact pairFields.left x y
    · exact pairFields.right x y
    · exact runMove s m d (pairFields.left x y)
    · exact runMove s m d (pairFields.right x y)

def inputAtomEq (b : Term 6) (s : Program 2) (m d x : Term n) :
    Proof Δ (.eq (.app (inputAtom b s) (five m d x x x)) (b.subst (six m d x x (run s m d x) x))) :=
  by
    apply emitEq <;> (try simp only [runSub]) <;> exact .refl _

end TimeTravelZF.Arithmetic.Certificate.SeedDescent.DepthFold
