import TimeTravelZF.CertificateFoldSchema

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.PathFold
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel (pair fst snd)
open TreeScan.Travel.Inputs (Test.correct)
open TreeScan.Travel.Agreement.ProofTree
variable {n : Nat} {Δ : List (Formula n)} {H r d p a b x y z i : Term n}


namespace Engine
variable (E : Engine)
def child (i x : Term n) := Term.binary E.branch i x
def combine (x a b : Term n) := Term.ternary E.assemble x a b
def read (i H r d p : Term n) := Path.lookup E.branch E.assemble i (Path.addr H d p) r

def smaller (i x : Term n) := lower (E.size x) (.unary .succ (E.size (E.child i x)))

def get (ih : Proof Δ (Path.below E.test H r (Path.addr H d p)))
    (ok : Proof Δ (Path.allowed H d p (E.size (E.frame p r))))
    (bit : Proof Δ (lower .one i)) :
    Proof Δ (.imp (E.smaller i (E.frame p r))
      (E.valid (E.child i (E.frame p r)) (E.read i H r d p))) := by
  let S := E.smaller i (E.frame p r)
  have h : Proof (S :: Δ) S := assumeEq
  have c := Path.atChild (Δ := S :: Δ) E.branch i p r
  have l := TreeScan.replaceBound (.refl _) (mapOne .succ (mapOne E.measure c.symmEq)) h
  have allowed := Path.down (PRA.under S ok) l (PRA.under S bit)
  have q := E.take (Path.childQuery (PRA.under S ih) (PRA.under S ok) l (PRA.under S bit))
  have e := Path.readChild E.branch E.assemble r (PRA.under S ok) l (PRA.under S bit)
  exact .impIntro ((mapTwo E.accept c.symmEq e).eqTrans (q.impElim allowed))

def Local := ∀ {m : Nat} {Γ : List (Formula m)} (x a b : Term m),
  Proof Γ (.imp (E.smaller .zero x) (E.valid (E.child .zero x) a)) →
  Proof Γ (.imp (E.smaller .one x) (E.valid (E.child .one x) b)) →
  Proof Γ (E.valid x (E.combine x a b))

def step (h : E.Local) : Path.Step E.test := by
  intro k Γ H r d p ih
  refine E.give (.impIntro ?_)
  let A := Path.allowed H d p (E.size (E.frame p r))
  have ok : Proof (A :: Γ) A := .logical (.premise .zero)
  have l := E.get (PRA.under A ih) ok (TreeScan.withinFromSub (zeroSub .one))
  have u := E.get (PRA.under A ih) ok (TreeScan.withinFromSub (diffSelf .one))
  have e := Path.runEq (Δ := A :: Γ) E.branch E.assemble p d H r
  exact (mapTwo E.accept (.refl _) e).eqTrans (h _ _ _ l u)

def run (r : Term n) := Path.run E.branch E.assemble (E.size r) r

def correct (h : E.Local) (r : Term n) : Proof Δ (E.valid r (E.run r)) := by
  have q := E.take (Δ := Δ) (Path.initial (E.step h) (E.size r) r)
  have e := Path.atRoot (Δ := Δ) E.branch r
  have u := Path.root (Δ := Δ) (E.size r)
  have v := TreeScan.replaceBound (.refl _) (mapOne E.measure e.symmEq) u.conjRight.conjLeft
  exact (mapTwo E.accept e.symmEq (.refl _)).eqTrans
    (q.impElim (.conjIntro u.conjLeft (.conjIntro v u.conjRight.conjRight)))

end Engine

end TimeTravelZF.Arithmetic.Certificate.PathFold