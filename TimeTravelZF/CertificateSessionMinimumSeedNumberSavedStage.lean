import TimeTravelZF.CertificateSessionMinimumSeedNumberSavedPeel
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.NumberSaved.Action
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan
open TreeScan.Travel.Agreement hiding project
open Uniform.Fields.SeedScanner
open ClaimCode.Path.ArithmeticRead (direct directValid)
open ClaimCode.Path (fromEnv)
open Template (Row HistoryRow)
open Template.Standard (Admissible)
open Pattern (Slots)
open MinimumFold.Pack (Expressible)
open MinimumFold.Pack.ContextCode
open Uniform (hypotheses)
variable {n m d : Nat} {Δ : List (Formula n)} {Γ : List (Formula 2)}
variable {w g a b c x y z : Term 2} {L : HistoryInduction.Language}
set_option maxHeartbeats 450000
set_option maxRecDepth 7500
set_option pp.maxSteps 130
open TreeScan.Travel (size cat catNil)
open CompileTerm.Checked.Cursor (post state subState preNil atTail atHead splitPost atEnd)
variable {i t : Term n}
open TreeScan.Travel.Inputs.Test (termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {e p q r u v : Term n}
open TreeScan.Travel (fst snd pair)
open MinimumFold.Pack (bind)
open PathFold.Packed
open Loop (X I)
open TreeScan.Travel.Inputs
open TreeScan.Travel (Law catCons)
open Scan.MP
open Stopping
open Uniform.Fields.SeedScanner.Quote (Link)
open SourceProgram.Checked.AllowanceRead (target)
open Safe (apply3)



open Template.Unfold (finish skip hit arity mapped applyRead grow)
open Base.Equations (result rows)
open CompileTerm.Checked (out arg valid)
open Uniform.Fields.SeedScanner
variable {a₀ b₀ c₀ d₀ x₀ y₀ z₀ w₀ g₀ v₀ f₀ : Term n}

open Pattern (expr)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.PhysicalLaunch.NumberSite.Fabric.Agree

open RootCut (four)
open GroupCode (operation)
open Inaccessible.Induction.Transfer
open MenuSaved (single)

open Script.Scan (tl liveEq needOne)
open Lifting (listEq listTail appParts)
open ClaimCode.Path (raised raiseApp vectorNil vectorCons appMove)


attribute [local irreducible] Arithmetic.Certificate.program
set_option maxRecDepth 7800
variable {k₀ : Term n}

/-- Parameters are the bound, width, context, argument, initial unary term,
shift, translated payload and starting depth. -/
structure Stage where
  op : Term 4 → Term 4
  value : ∀ {n}, Term n → Term n → Term n → Term n → Term n → Term n
  sub : ∀ {n l} (k e x d i : Term n) (σ : Fin n → Term l),
    (value k e x d i).subst σ =
      value (k.subst σ) (e.subst σ) (x.subst σ) (d.subst σ) (i.subst σ)
  advance : ∀ {n} {Γ : List (Formula n)} {w g x k e y d i t : Term n},
    Proof Γ (envOk w g) → Proof Γ (expression w x) → Proof Γ (Internal.lower k (.unary .succ i)) →
    Reads Γ w g x t (value k e y d i) →
    Reads Γ w g x (.unary (single op) t) (value k e y d (.unary .succ i))

namespace Stage
variable (S : Stage)
def left (v : Fin 8 → Term n) (i : Term n) := run S.op i (v 4)
def right (v : Fin 8 → Term n) (i : Term n) := S.value (v 0) (v 5) (v 6) (v 7) i
def claim (v : Fin 8 → Term n) (i c : Term n) :=
  Formula.conj (envOk (v 1) (v 2)) (.conj (expression (v 1) (v 3))
    (.conj (expression .one (S.left v i)) (.conj (expression (v 1) (S.right v i))
      (checked c (v 1) (v 2) (equals (call (v 3) (S.left v i)) (S.right v i))))))

def iteration : RowIteration 7 where
  claim := S.claim
  free _ _ _ := .conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))))
  sub := by
    intro n l v i c σ
    simp only [claim,left,right,S.sub,run,envOk,expression,Assembly.checked,seq,equals,call,appCode,out,
      cons,Formula.subst,Term.subst_binary,Term.subst_one,Term.subst_zero,Term.subst_unary]
  move := by
    intro n Γ v i a b e h
    have l := h.conjRight.conjRight
    exact .conjIntro h.conjLeft (.conjIntro h.conjRight.conjLeft
      (.conjIntro l.conjLeft (.conjIntro l.conjRight.conjLeft
        ((mapOne (course Base.proofStep) e).eqTrans l.conjRight.conjRight))))

variable {v : Fin 8 → Term n}
def unpack (h : Proof Δ (S.claim v i t)) :
    Reads Δ (v 1) (v 2) (v 3) (S.left v i) (S.right v i) :=
  let l := h.conjRight.conjRight
  ⟨l.conjLeft,ok h.conjRight.conjLeft l.conjLeft,l.conjRight.conjLeft,_,l.conjRight.conjRight⟩

def pack (ctx : Proof Δ (envOk (v 1) (v 2))) (hx : Proof Δ (expression (v 1) (v 3)))
    (r : Reads Δ (v 1) (v 2) (v 3) (S.left v i) (S.right v i)) :
    Proof Δ (S.claim v i r.link.row.code) :=
  .conjIntro ctx (.conjIntro hx (.conjIntro r.small (.conjIntro r.link.right r.link.row.check)))

def step : S.iteration.Step := by
  let v := RowIteration.vars 7
  let Γ := [S.iteration.input]
  have h : Proof Γ S.iteration.input := .logical (.premise .zero)
  have q : Proof Γ (S.claim v (.var 0) (.var 1)) := h.conjRight
  let ctx := q.conjLeft
  let okx := q.conjRight.conjLeft
  let r := S.advance (e := v 5) (y := v 6) (d := v 7) ctx okx h.conjLeft (S.unpack q)
  let a : Reads Γ (v 1) (v 2) (v 3) (S.left v (.unary .succ (.var 0)))
      (S.right v (.unary .succ (.var 0))) :=
    change r (Sequence.next (single S.op) (.var 0) (v 4))
  exact ⟨_,S.pack (v := v) (i := .unary .succ (.var 0)) ctx okx a⟩

def vector (k w g x t e y d : Term n) : Fin 8 → Term n :=
  Fin.cases k (Fin.cases w (Fin.cases g (Fin.cases x (Fin.cases t
    (Fin.cases e (Fin.cases y (Fin.cases d Fin.elim0)))))))

def iterate (ctx : Proof Δ (envOk w₀ g₀)) (hx : Proof Δ (expression w₀ x₀))
    (h : Reads Δ w₀ g₀ x₀ t (S.value k₀ e y₀ d₀ .zero)) :
    Reads Δ w₀ g₀ x₀ (run S.op k₀ t) (S.value k₀ e y₀ d₀ k₀) := by
  let v := vector k₀ w₀ g₀ x₀ t e y₀ d₀
  let r := S.pack (v := v) (i := .zero) ctx hx (init S.op h)
  exact S.unpack (v := v) (i := k₀) (S.iteration.finish S.step (v := v) r)

end Stage

end TimeTravelZF.Arithmetic.Certificate.NumberSaved.Action
