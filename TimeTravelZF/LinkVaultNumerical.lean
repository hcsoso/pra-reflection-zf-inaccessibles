import TimeTravelZF.LinkVaultCases
import TimeTravelZF.BookEquation

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Cert
namespace Vault
variable {vault ident : Term n}
open Library
variable {driver : Program 4} {R : Formula n}

def needsReturn : Tree → Prop
  | .nonzero .. => False
  | _ => True

def ReturningStock (Δ : List (Formula n)) (x ctx : Term n) (R : Formula n) :=
  ∀ e ∈ Stock.sourceStock, e.valid → needsReturn e.tree → Proof Δ (.imp
    (.conj (.eq x (.binary (Source.Quote.addr e.tree e.ctx) .zero .zero))
      (.eq ctx (Stock.ctxAt e .zero .zero))) R)

def ReturningBooks (Δ : List (Formula n)) (x ctx : Term n) (R : Formula n) :=
  ∀ (idx : Nat) (path : List Bool), idx < 13 → ∀ z : Library.Site, Reach (startAt idx) path z →
    z.Valid → outstanding z.tree → needsReturn z.tree →
    Proof Δ (.imp (.conj (.eq x (Library.address (idx,path))) (.eq (TreeScan.ctx x) ctx)) R)

def stockCases (ok : Proof Δ (Library.Eval.sound w ctx)) (rest : ReturningStock Δ x ctx R) :
    ArithmeticCases Δ x ctx R := by
  rintro ⟨t,Γ⟩ listed valid
  cases t
  case nonzero a e =>
    let entry := Stock.Entry.mk (.nonzero a e) Γ
    let Q := Formula.conj (.eq x (.binary (Source.Quote.addr entry.tree Γ) .zero .zero))
      (.eq ctx (Stock.ctxAt entry .zero .zero))
    have h := branchAssumption (Δ := Δ) Q
    exact .impIntro (Library.Eval.exclude (Γ := Γ) (PRA.under Q ok)
      (Proof.conjRight h).symmEq (t := a) (e := e) (o := 0) (m := 0) (valid.2 0 0))
  all_goals exact rest _ listed valid trivial

def bookCases (ok : Proof Δ (Library.Eval.sound w ctx)) (rest : ReturningBooks Δ x ctx R) :
    Interiors Δ x ctx R := by
  rintro idx path lt ⟨t,o,m,Γ⟩ reach valid pending
  cases t
  case nonzero a e =>
    let Q := Formula.conj (.eq x (Library.address (idx,path))) (.eq (TreeScan.ctx x) ctx)
    have h := branchAssumption (Δ := Δ) Q
    have same := (Library.Encode.context (Δ := Q :: Δ) reach).symmEq.eqTrans
      ((ctxMap (Proof.conjLeft h)).symmEq.eqTrans (Proof.conjRight h))
    exact .impIntro (Library.Eval.exclude (Γ := Γ) (PRA.under Q ok) same
      (t := a) (e := e) (o := o) (m := m) valid.2)
  all_goals exact rest idx path lt _ reach valid pending trivial

namespace NumericRows
open Library.Encode Source.Quote
variable {Γ : Ctx}

def other {j : Nat} (ne : j ≠ 6) (w a : Term n) :
    Proof Δ (Library.Eval.holds w (tagTerm j a)) :=
  .impIntro (.absurd (.impElim (Anchor.distinct j 6 ne) ((headEq _ _).symmEq.eqTrans assumeEq)))

def transfer (eq : Proof Δ (.eq f h)) (good : Proof Δ (Library.Eval.holds w h)) :
    Proof Δ (Library.Eval.holds w f) := by
  have e := mapOne .rightCode (mapOne .pred eq)
  have head := mapOne .leftCode (mapOne .pred eq)
  exact .impIntro (PRA.under _ (mapTwo numberAt (.refl w) (mapOne .leftCode e)) |>.eqTrans
    ((Proof.impElim (PRA.under _ good) ((PRA.under _ head.symmEq).eqTrans assumeEq)).eqTrans
      (PRA.under _ (mapTwo numberAt (.refl _) (mapOne .rightCode e.symmEq)))))

def entry (A : F) (ok : Library.Eval.Equations Δ Γ (Library.Eval.frame w)) (hit : A ∈ Γ) :
    Proof Δ (Library.Eval.holds w (val (form A))) := by
  cases A
  case numEq t u =>
    have key := Encode.join (Encode.ident (Δ := Δ) (num t)) (Encode.ident (num u))
    have eq := (Library.Eval.frameEq w t).eqTrans
      ((ok t u hit).eqTrans (Library.Eval.frameEq w u).symmEq)
    have p := tailEq (Δ := Δ) (.numeral 6) (.binary .pairCode (val (num t)) (val (num u)))
    have a := (mapOne .leftCode p).eqTrans (pairFields.left _ _)
    have b := (mapOne .rightCode p).eqTrans (pairFields.right _ _)
    exact transfer (Encode.tag 6 key) (.impIntro (PRA.under _
      ((mapTwo numberAt (.refl w) a).eqTrans (eq.eqTrans (mapTwo numberAt (.refl w) b.symmEq)))))
  all_goals simp only [form]; exact transfer (Encode.tag _ (Encode.ident _)) (other (by decide) _ _)

def build (Γ : Ctx) (ok : Library.Eval.Equations Δ Γ (Library.Eval.frame w)) :
    Proof Δ (Library.Eval.sound w (val (Encode.env Γ))) := by
  match Γ with
  | [] => exact Rows.rewrite Encode.zero.symmEq Encode.zero.symmEq Encode.zero.symmEq (Library.Eval.empty w)
  | A :: rest =>
    have head := entry A ok (List.mem_cons_self ..)
    have tail := build rest (ok.keep (fun _ h => List.mem_cons_of_mem A h))
    have eq := cons (Encode.ident (Δ := Δ) (form A)) (Encode.ident (Encode.env rest))
    exact Rows.rewrite eq.symmEq eq.symmEq eq.symmEq (Library.Eval.addEntry tail head)
termination_by structural Γ

def objectTail (ok : Proof Δ (Library.Eval.sound w ctx)) (same : Builds Δ (Encode.env Γ) ctx)
    (v : Term n) : Proof Δ (Library.Eval.sound (Env.extended false w v)
      (val (Encode.env (Γ.map F.lift)))) :=
  build _ ((Library.Eval.hypotheses ok same).objectTail v)

def numberTail (ok : Proof Δ (Library.Eval.sound w ctx)) (same : Builds Δ (Encode.env Γ) ctx)
    (v : Term n) : Proof Δ (Library.Eval.sound (Env.extended true w v)
      (val (Encode.env (Γ.map F.liftN)))) :=
  build _ ((Library.Eval.hypotheses ok same).numberTail v)
end NumericRows

/-- This is a conditional elimination rule. Structural certificates
alone do not establish the numerical hypothesis for the current frame. -/
def State.numericalCases (old : State Δ driver p i g s x ctx pc w xs a book log refs kids vault)
    (ok : Proof Δ (Library.Eval.sound w ctx)) (step : Next Δ driver p i R)
    (quotes : ReturningBooks Δ x ctx R) (arith : ReturningStock Δ x ctx R)
    (rest : Residual Δ driver p i g s x ctx pc w xs a book log refs kids vault R) : Proof Δ R :=
  old.cases step (bookCases ok quotes) (stockCases ok arith) rest
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
