import TimeTravelZF.CertificateSessionMinimumSeedScannerAssertion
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

variable {c : Term n}
open Lifting (ensure flagLive)
def change (e : Proof Δ (.eq x y)) (h : Proof Δ (earlier (index d c x) m))
    (ctx : Proof Δ (envOk d c)) (ok : Proof Δ (expression d x)) (r : Case m d c y) :
    Proof Δ (result d c x) :=
  resultMove e.symmEq (.refl _) (.refl _)
    (((r (changeEarlier e h)).impElim ctx).impElim ((mapTwo Expression.valid e.symmEq (.refl _)).eqTrans ok))

def Route (s f : Program 2) (m d c a x : Term n) :=
  ∀ {Γ : List (Formula n)}, Proof Γ (gets s f (cons a x) d .one) →
    Proof Γ (earlier (index d c (cons a x)) m) →
    Proof Γ (envOk d c) → Proof Γ (expression d (cons a x)) → Proof Γ (result d c (cons a x))

def reject : Route s (.zero 2) m d c a x := by
  intro Γ h _ _ _
  exact .absurd (.impElim (.succNotZero .zero)
    (h.symmEq.eqTrans (.equation (.zero (env s (cons a x) d)))))

def route (j : Nat) (yes : Case m d c (cons (.numeral j) x))
    (no : Route s g m d c a x) : Route s (Symbol.branch j f g) m d c a x := by
  intro Γ h old ctx ok
  let ρ := env s (cons a x) d
  let b := Symbol.flag (lhs X) (constNat 2 j)
  refine TreeScan.Orient.split (.eq (.app b ρ) .zero) ?_ ?_
  · have e := takeZero b g f ρ (Δ := Formula.eq (.app b ρ) .zero :: Γ)
      (.logical (.premise .zero)) (.refl _)
    exact no (e.symmEq.eqTrans (PRA.under _ h)) (PRA.under _ old) (PRA.under _ ctx) (PRA.under _ ok)
  · have eq := flagLive (Δ := nonzeroTerm (.app b ρ) :: Γ)
      (MP.left (sourceAt s (cons a x) d)) (constantAt j ρ) (.logical (.premise .zero))
    exact change (mapTwo .nodeCode eq (.refl x)) (PRA.under _ old) (PRA.under _ ctx) (PRA.under _ ok) yes

def dispatch (s f : Program 2)
    (opening : ∀ {Γ : List (Formula n)} (x w : Term n),
      Proof Γ (.eq (.binary Expression.valid x w) .one) → Proof Γ (gets s (Symbol.ensure X f) x w .one))
    (r : ∀ a x : Term n, Route s f m d c a x) (x : Term n) :
    Case m d c x := by
  intro Γ old
  let K := envOk d c
  let H := Formula.eq (.binary Expression.valid x d) .one
  have ok : Proof (H :: K :: Γ) H := .logical (.premise .zero)
  have split := (ensure (sourceAt s _ _) (opening _ _ ok)).conjLeft
  refine .impIntro (.impIntro (change (PairRange.nonempty split).symmEq (PRA.under _ (PRA.under _ old)) (.logical (.premise (.succ .zero))) ok ?_))
  intro Ω ih
  refine .impIntro (.impIntro ?_)
  let y := cons (.unary .leftCode (.unary .pred x)) (.unary .rightCode (.unary .pred x))
  have good : Proof (Formula.eq (.binary Expression.valid y d) .one :: K :: Ω)
      (.eq (.binary Expression.valid y d) .one) := .logical (.premise .zero)
  exact r _ _ (ensure (sourceAt s _ _) (opening _ _ good)).conjRight (PRA.under _ (PRA.under _ ih)) (.logical (.premise (.succ .zero))) good
def varCase (m d c x : Term n) : Case m d c (cons .zero x) := by
  intro Γ _
  exact .impIntro (.impIntro (variableCase (.logical (.premise (.succ .zero))) (Lifting.varBound assumeEq)))

def appCase (m d c a b x : Term n) : Case m d c (appCode a b x) := by
  intro Γ ih
  let H := expression d (appCode a b x)
  let K := envOk d c
  have valid : Proof (H :: K :: Γ) (Cursor.ready d c a b x) :=
    .conjIntro (.logical (.premise (.succ .zero))) (.logical (.premise .zero))
  have h := Cursor.final respects valid (PRA.under H (PRA.under K ih))
  exact .impIntro (.impIntro ((mapOne (course Base.proofStep) (applyRead _ _ _ _ _)).eqTrans h))

def appNode (m d c x : Term n) : Case m d c (cons .one x) := by
  intro Γ ih
  let H := expression d (cons .one x)
  have ok : Proof (H :: envOk d c :: Γ) H := .logical (.premise .zero)
  exact .impIntro (.impIntro (change (appShape ok) (PRA.under _ (PRA.under _ ih))
    (.logical (.premise (.succ .zero))) ok (appCase _ _ _ _ _ _)))

def termCase (m d c x : Term n) : Case m d c x :=
  dispatch Expression.step termCases classify
    (fun _ _ => route 0 (varCase _ _ _ _) (route 1 (appNode _ _ _ _) reject)) x

def prefixStep : Prefix.Step test := by
  intro j Γ i m h
  refine encode (.impIntro ?_)
  let E := Formula.eq (index (fst (depth i)) (snd (depth i)) (source i)) i
  have e : Proof (E :: Γ) E := .logical (.premise .zero)
  exact termCase _ _ _ _ (liveEq (mapTwo (Prefix.before test) e.symmEq (.refl m)) (PRA.under E h))

end Eval

def evaluate (ctx : Proof Δ (envOk w g₀)) (ok : Proof Δ (expression w x)) :
    Row Δ w g₀ (equals (call w x) x) :=
  ⟨_,Eval.respects (Prefix.run Eval.test Eval.prefixStep _ .zero) ctx ok⟩
end TimeTravelZF.Arithmetic.Certificate.CompileTerm.Checked
