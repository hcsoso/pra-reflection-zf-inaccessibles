import TimeTravelZF.CertificatePathActionVector

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path.Fusion
open Program PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Agreement hiding project
open Script.Scan (nonzeroTerm liveEq needLive needOne)
open Indexed (X W fetch scan)
open Descent (source depth room normalize give take)
open TreeScan.Travel.Inputs.Test (correct)
variable {n : Nat} {Δ : List (Formula n)} {x y z a b w m i d v : Term n}
variable {s f g : Program 2}

open Lifting (count)


open Recover (ref)
open Walk (Action)
open TreeScan (incBound withinFromSub extendBound)
open Lifting (appShape appParts appBound termCases classify listEq listTail moveCount ensure flagLive)
variable {t j : Term n} {bck : Bool}

variable {p : Params n}

open TreeScan.Travel (fst snd pair)

def unpack (m : Term n) : Params n := ⟨fst (fst m), snd (fst m), fst (snd m), snd (snd m)⟩
def guarded (bck : Bool) (x m : Term n) :=
  Formula.imp (lower (unpack m).d (unpack m).j) (claim bck (unpack m) x)
def template (bck : Bool) := guarded (n := 2) bck (.var 0) (.var 1)
def test (bck : Bool) := normalize (TreeScan.Travel.Inputs.Test.code (template bck))

theorem plain (bck : Bool) : QuantifierFree (template bck) :=
  .imp (.eq _ _) (.conj (.imp (.eq _ _) (.eq _ _))
    (.imp (.imp (.eq _ _) .falsum) (.eq _ _)))

theorem instanceEq (bck : Bool) (x m : Term n) :
    (template bck).subst (slots x m) = guarded bck x m := by
  cases bck <;>
    simp only [template,guarded,unpack,lower,claim,termClaim,argsClaim,eqT,eqV,lhsT,lhsV,rhsT,rhsV,
      expression,nonzeroTerm,Formula.neg,count,counted,op,height,raised,vector,fst,snd,
      Bool.not_true,Bool.not_false,ite_true,Bool.false_eq_true,ite_false,
      Walk.Action.term,Walk.Action.vector,Walk.left,Walk.right,Walk.value,Walk.Action.mode,
      Walk.ordinary,Walk.parameter,Term.subst_ternary,Formula.subst,Term.subst_binary,
      Term.subst_unary,Term.subst_one,Term.subst_zero,Term.subst,slots,Fin.cases_zero] <;> rfl

def encode (h : Proof Δ (guarded bck x m)) : Proof Δ (Prefix.holds (test bck) x m) := by
  rw [← instanceEq] at h
  exact give ((TreeScan.Travel.Inputs.Test.correct (slots x m) (plain bck)).give h)

def decode (h : Proof Δ (Prefix.holds (test bck) x m)) : Proof Δ (guarded bck x m) := by
  rw [← instanceEq]
  exact (TreeScan.Travel.Inputs.Test.correct (slots x m) (plain bck)).take (take h)

def step (bck : Bool) : Prefix.Step (test bck) := by
  intro k Γ x m h
  refine encode (.impIntro ?_)
  let H := lower (unpack m).d (unpack m).j
  have le : Proof (H :: Γ) H := .logical (.premise .zero)
  have ih : Earlier (H :: Γ) bck (unpack m) x := by
    refine ⟨le, ?_⟩
    intro Ω f y lt
    exact (decode (Prefix.get _ (f (PRA.under _ h)) lt)).impElim (f le)
  exact .conjIntro (termCase _ _ _ ih) (listCase _ _ _ ih)

def run (bck : Bool) (x m : Term n) : Proof Δ (guarded bck x m) :=
  decode (Prefix.run (test bck) (step bck) _ _)

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path.Fusion