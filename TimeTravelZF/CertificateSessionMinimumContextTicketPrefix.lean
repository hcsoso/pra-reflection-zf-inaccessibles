import TimeTravelZF.CertificateSessionMinimumContextTicketStep

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Admission.Verify.Ticket
open Program Stopping Coding PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Template (Row pairMove)
open TreeScan.Travel (pair fst snd)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate (leftField rightField)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open Uniform.Fields.SeedScanner.Safe
open SourceProgram.Checked
open MinimumFold (Search)
variable {n m : Nat} {Δ : List (Formula n)} {w g x y a b r c : Term n}
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000


namespace Prefix
open TreeScan.Travel (cat catNil catCons)
open AnswerCode (head rest)
open TreeScan.Travel.Inputs.Test (termEq)
variable (u : Term 1)
variable {e s : Term n}


def ready (e : Term n) :=
  Formula.conj (needs e) (checked (base e) (W e) (G e) (goal u .zero e))

def invariant (x e : Term n) :=
  Formula.conj (.eq (head (run u x e)) x)
    (.imp (ready u e) (condition u (run u x e) e))

def change {p q y' : Term n} (ep : Proof Δ (.eq p q)) (ex : Proof Δ (.eq x y'))
    (h : Proof Δ (checked q (W e) (G e) (goal u y' e))) :
    Proof Δ (checked p (W e) (G e) (goal u x e)) := by
  have ec := mapTwo Lists.append ex (.refl (suffix e))
  have eq := mapTwo (Search.legacy u).guarded.machine ec (.refl (fuel e))
  exact (mapOne (course Base.proofStep) ep).eqTrans (h.eqTrans
    (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (move eq.symmEq (.refl _)))))

def start (e : Term n) : Proof Δ (invariant u .zero e) := by
  have h := nilEq (Δ := Δ) u e
  have hx := (mapOne tailP h).eqTrans (pairFields.tailNode _ _)
  have hc := (mapOne headP h).eqTrans (pairFields.headNode _ _)
  refine .conjIntro hx (.impIntro ?_)
  have v : Proof (ready u e :: Δ) (ready u e) := .logical (.premise .zero)
  exact .conjIntro v.conjLeft (change u (PRA.under _ hc) (PRA.under _ hx) v.conjRight)

def grow (x : Term n) (ih : Proof Δ (invariant u y e)) :
    Proof Δ (invariant u (cons x y) e) := by
  have h := consEq (Δ := Δ) u x y e
  have hx := (mapOne tailP h).eqTrans (pairFields.tailNode _ _)
  have hc := (mapOne headP h).eqTrans (pairFields.headNode _ _)
  refine .conjIntro (hx.eqTrans (mapTwo .nodeCode (.refl x) ih.conjLeft)) (.impIntro ?_)
  have old := Proof.impElim (PRA.under (ready u e) ih.conjRight) (.logical (.premise .zero))
  exact .conjIntro old.conjLeft
    (change u (PRA.under _ hc) (PRA.under _ hx) (advance u x old))

theorem sub (x e : Term n) :
    (invariant u (.var 0) (.var 1)).subst (slots x e) = invariant u x e := by
  simp only [invariant,condition,needs,ready,checked,envOk,expression,seq,cons,subGoal,
    W,G,arg,head,rest,base,run,Formula.subst,Term.subst_binary,Term.subst_unary,
    Term.subst_one,Term.subst_zero,Term.subst,slots,Fin.cases_zero]
  rfl

def verify (x e : Term n) : Proof Δ (invariant u x e) :=
  AnswerCode.Route.Plan.inductionOn (invariant u)
    (.conj (.eq _ _) (.imp (.conj (.conj (.eq _ _) (.eq _ _)) (.eq _ _))
      (.conj (.conj (.eq _ _) (.eq _ _)) (.eq _ _))))
    (sub u) (start u) (fun a _ _ ih => grow u a ih) x e

def generate (x : Term n) (h : Proof Δ (ready u e)) :
    Row Δ (W e) (G e) (goal u x e) := by
  have all := verify (Δ := Δ) u x e
  have r := (all.conjRight.impElim h).conjRight
  exact ⟨rest (run u x e),change u (.refl _) all.conjLeft.symmEq r⟩

def peel {i j t : Term n} (k : Proof Δ (.eq t (cons i j))) :
    Proof Δ (.eq (head t) i) × Proof Δ (.eq (rest t) j) :=
  ⟨(mapOne tailP k).eqTrans (pairFields.tailNode _ _),
    (mapOne headP k).eqTrans (pairFields.headNode _ _)⟩

def prepend (x y c : Term n) (ctx : Proof Δ (envOk w g)) (hr : Proof Δ (expression w r))
    (h : Row Δ w g (accepts ((Search.legacy u).guarded.symbol y c) r)) :
    Row Δ w g (accepts ((Search.legacy u).guarded.symbol (cat x y) c) r) := by
  let e := cons w (cons g (cons r (cons c (cons y h.code))))
  have h₀ : Proof Δ (.eq e (cons w (cons g (cons r (cons c (cons y h.code)))))) := .refl _
  have p := peel h₀
  have q := peel p.2
  have t := peel q.2
  have l := peel t.2
  have s := peel l.2
  have atList (i : Term n) := mapTwo Lists.append (.refl i) s.1
  have first := mapTwo (Search.legacy u).guarded.machine ((atList .zero).eqTrans (catNil y)) l.1
  have readyAt : Proof Δ (ready u e) := by
    refine .conjIntro (.conjIntro ((mapTwo Context.valid q.1 p.1).eqTrans ctx)
      ((mapTwo Expression.valid t.1 p.1).eqTrans hr)) ?_
    exact (mapOne (course Base.proofStep) s.2).eqTrans (h.check.eqTrans
      (mapTwo .nodeCode p.1.symmEq (mapTwo .nodeCode q.1.symmEq (move first.symmEq t.1.symmEq))))
  have last := mapTwo (Search.legacy u).guarded.machine (atList x) l.1
  have out := generate u x readyAt
  exact ⟨_,out.check.eqTrans (mapTwo .nodeCode p.1 (mapTwo .nodeCode q.1 (move last t.1)))⟩

end Prefix
end TimeTravelZF.Arithmetic.Certificate.Admission.Verify.Ticket
