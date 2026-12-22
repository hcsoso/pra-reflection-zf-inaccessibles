import TimeTravelZF.CertificateSessionMinimumSeedScannerMachine
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.CompileTerm.Checked
open Program PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Agreement hiding project
open Script.Scan (nonzeroTerm liveEq needLive needOne)
open Indexed (X W fetch scan)
open Descent (source depth normalize give take)
open TreeScan.Travel.Inputs.Test (correct)
variable {n : Nat} {Δ : List (Formula n)} {x y z a b w m i d v : Term n}
variable {s f g : Program 2}
set_option maxHeartbeats 650000
open Lifting (appShape appParts appBound termCases classify count listEq listTail moveCount)

open ClaimCode.Path (vectorCons vectorNil vectorMove appMove)
open TreeScan.Travel (cat catCons catNil fst snd)
open Walk (Action)
variable {p t u r : Term n}

open TreeScan.Travel (snoc snocNil snocCons pair size)
open Template (Row pairMove)
variable {g₀ : Term n}
namespace Eval
open Cursor (tree index memory)

def goal (w g₀ x : Term n) := Formula.imp (envOk w g₀) (.imp (expression w x) (result w g₀ x))
def onIndex (i : Term n) :=
  let w := fst (depth i)
  let c := snd (depth i)
  Formula.imp (.eq (index w c (source i)) i) (goal w c (source i))
def template := onIndex (.var (n := 2) 0)
def test := normalize (TreeScan.Travel.Inputs.Test.code template)
def earlier (i m : Term n) := Prefix.below test i m

theorem plain : QuantifierFree template :=
  .imp (.eq _ _) (.imp (.eq _ _) (.imp (.eq _ _) (.eq _ _)))

theorem instanceEq (i m : Term n) : template.subst (slots i m) = onIndex i := by
  simp only [template,onIndex,Descent.source,Descent.depth,goal,envOk,expression,result,cert,call,out,
    RootCode.application,appCode,cons,Assembly.checked,seq,equals,index,WidthScan.key,WidthScan.reserve,
    TreeScan.Travel.plus,pair,fst,snd,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst]
  rfl

def encode (h : Proof Δ (onIndex i)) : Proof Δ (Prefix.holds test i m) := by
  rw [← instanceEq i m] at h
  exact give ((correct (slots i m) plain).give h)

def decode (h : Proof Δ (Prefix.holds test i m)) : Proof Δ (onIndex i) := by
  rw [← instanceEq i m]
  exact (correct (slots i m) plain).take (take h)


def resultMove (p : Proof Δ (.eq x y)) (q : Proof Δ (.eq w a)) (e : Proof Δ (.eq g₀ b))
    (h : Proof Δ (result w g₀ x)) : Proof Δ (result a b y) := by
  have c := mapTwo (scan code) p (mapTwo .pairCode q e)
  have l := mapTwo .nodeCode (.refl .one) (mapTwo .nodeCode q
    (mapTwo .nodeCode (mapOne compiler p) (mapTwo RootCode.arguments q q)))
  exact (mapOne (course Base.proofStep) c.symmEq).eqTrans (h.eqTrans
    (mapTwo .nodeCode q (mapTwo .nodeCode e (pairMove 1 l p))))

def respects : Cursor.Respect test code := by
  intro j Γ w c x m h ctx ok
  let d := pair w c
  have l := pairFields.left (Γ := Γ) x (WidthScan.reserve x d)
  have r := WidthScan.extract (Δ := Γ) x d
  have u := (mapOne .leftCode r).eqTrans (pairFields.left w c)
  have v := (mapOne .rightCode r).eqTrans (pairFields.right w c)
  have q := mapTwo .pairCode u v
  have e := mapTwo .pairCode l (mapTwo .add l (mapTwo .add l q))
  exact resultMove l u v ((((decode h).impElim e).impElim
    ((mapTwo Context.valid v u).eqTrans ctx)).impElim ((mapTwo Expression.valid l u).eqTrans ok))

def Case (m d c x : Term n) :=
  ∀ {Γ : List (Formula n)}, Proof Γ (earlier (index d c x) m) → Proof Γ (goal d c x)

def changeEarlier {c : Term n} (e : Proof Δ (.eq x y)) (h : Proof Δ (earlier (index d c x) m)) :
    Proof Δ (earlier (index d c y) m) :=
  liveEq (mapTwo (Prefix.before test) (Descent.keyEq (pair d c) e) (.refl m)) h
end Eval
end TimeTravelZF.Arithmetic.Certificate.CompileTerm.Checked
