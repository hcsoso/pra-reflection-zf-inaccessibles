import TimeTravelZF.ArithmeticStock
import TimeTravelZF.ConstructorRows

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace Stock
open Script.Scan

def keyTerm (op ctx : Term n) := Term.binary .pairCode op ctx
def hit (e : Entry) (op ctx : Term n) :=
  Formula.eq (keyTerm op ctx) (.binary e.code op ctx)

def keyEq (op ctx : Term n) : Proof Δ (.eq (.binary inputKey op ctx) (keyTerm op ctx)) := by
  let xs : Fin 2 → Term n := Fin.cases op (Fin.cases ctx Fin.elim0)
  exact binaryComp .pairCode (.proj 0) (.proj 1) xs (.equation (.proj 0 xs)) (.equation (.proj 1 xs))

def difference (e : Entry) (op ctx : Term n) := Term.binary (distance inputKey e.code) op ctx

def differenceEq (e : Entry) (op ctx : Term n) :
    let a := keyTerm op ctx
    let b := Term.binary e.code op ctx
    Proof Δ (.eq (difference e op ctx) (.binary .add (.binary .sub a b) (.binary .sub b a))) := by
  let xs : Fin 2 → Term n := Fin.cases op (Fin.cases ctx Fin.elim0)
  exact binaryComp .add _ _ xs
    (binaryComp .sub inputKey e.code xs (keyEq op ctx) (.refl _))
    (binaryComp .sub e.code inputKey xs (.refl _) (keyEq op ctx))

def hitZero {e : Entry} {op ctx : Term n} (h : Proof Δ (hit e op ctx)) :
    Proof Δ (.eq (difference e op ctx) .zero) := by
  have l := (mapTwo .sub h (.refl _)).eqTrans (diffSelf _)
  have r := (mapTwo .sub (.refl _) h).eqTrans (diffSelf _)
  exact (differenceEq e op ctx).eqTrans ((mapTwo .add l r).eqTrans (addZero _))

def zeroHit {e : Entry} {op ctx : Term n} (h : Proof Δ (.eq (difference e op ctx) .zero)) :
    Proof Δ (hit e op ctx) := by
  have z := (differenceEq e op ctx).symmEq.eqTrans h
  have l := (cancelAdd _ _).symmEq.eqTrans ((mapTwo .sub z (.refl _)).eqTrans (zeroSub _))
  have r := (cancelFirst _ _).symmEq.eqTrans ((mapTwo .sub z (.refl _)).eqTrans (zeroSub _))
  exact bothSubZero l r

def testAt (es : List Entry) (op ctx : Term n) := Formula.eq (.binary (lookup es) op ctx) .one

def here {e : Entry} {es : List Entry} {op ctx : Term n}
    (h : Proof Δ (.eq (difference e op ctx) .zero)) : Proof Δ (testAt (e :: es) op ctx) := by
  let xs : Fin 2 → Term n := Fin.cases op (Fin.cases ctx Fin.elim0)
  exact takeZero (distance inputKey e.code) (constNat 2 1) (lookup es) xs h (oneEq xs)

def miss {e : Entry} (es : List Entry) {op ctx : Term n}
    (h : Proof Δ (nonzeroTerm (difference e op ctx))) :
    Proof Δ (.eq (.binary (lookup (e :: es)) op ctx) (.binary (lookup es) op ctx)) := by
  let xs : Fin 2 → Term n := Fin.cases op (Fin.cases ctx Fin.elim0)
  exact takeSucc (distance inputKey e.code) (constNat 2 1) (lookup es) xs
    (.impElim (zeroCases _) h) (.refl _)

def later (e : Entry) {es : List Entry} {op ctx : Term n}
    (h : Proof Δ (testAt es op ctx)) : Proof Δ (testAt (e :: es) op ctx) := by
  let P := Formula.eq (difference e op ctx) .zero
  have split : Proof Δ (.imp P.neg P.neg) := .impIntro (.logical (.premise .zero))
  refine casesOf (P := P) (Q := P.neg) split (here assumeEq) ?_
  exact (miss (e := e) es (.logical (.premise .zero))).eqTrans (PRA.under _ h)

/-- A concrete position is data for building a proof, even if identical
arithmetic instructions occur more than once. -/
def introduce {e : Entry} {es : List Entry} {op ctx : Term n}
    (i : Nat) (pos : es[i]? = some e) (h : Proof Δ (hit e op ctx)) : Proof Δ (testAt es op ctx) := by
  match es, i with
  | [], _ => simp at pos
  | _ :: _, 0 =>
    simp only [List.getElem?_cons_zero,Option.some.injEq] at pos
    subst e
    exact here (hitZero h)
  | x :: xs, k+1 =>
    exact later x (introduce (es := xs) k (by simpa using pos) h)
termination_by i

def eliminate {Δ : List (Formula n)} {R : Formula n} (es : List Entry) (op ctx : Term n)
    (h : Proof Δ (testAt es op ctx))
    (branch : ∀ e ∈ es, Proof Δ (.imp (hit e op ctx) R)) : Proof Δ R := by
  match es with
  | [] =>
    let xs : Fin 2 → Term n := Fin.cases op (Fin.cases ctx Fin.elim0)
    exact .absurd (.impElim (.succNotZero .zero) (h.symmEq.eqTrans (.equation (.zero xs))))
  | e :: es =>
    let P := Formula.eq (difference e op ctx) .zero
    have split : Proof Δ (.imp P.neg P.neg) := .impIntro (.logical (.premise .zero))
    refine casesOf (P := P) (Q := P.neg) split ?_ ?_
    · exact .impElim (PRA.under _ (branch e (List.mem_cons_self ..))) (zeroHit assumeEq)
    · have nz : Proof (P.neg :: Δ) P.neg := .logical (.premise .zero)
      exact eliminate es op ctx ((miss es nz).symmEq.eqTrans (PRA.under _ h))
        (fun a ha => PRA.under _ (branch a (List.mem_cons_of_mem _ ha)))
termination_by structural es

def keyParts {e : Entry} {op ctx : Term n} (h : Proof Δ (hit e op ctx)) :
    Proof Δ (.conj (.eq op (.binary (Source.Quote.op e.tree) op ctx))
      (.eq ctx (.binary (Source.Quote.contextP e.ctx) op ctx))) := by
  let xs : Fin 2 → Term n := Fin.cases op (Fin.cases ctx Fin.elim0)
  have pair := h.eqTrans (binaryComp .pairCode (Source.Quote.op e.tree)
    (Source.Quote.contextP e.ctx) xs (.refl _) (.refl _))
  exact .conjIntro ((pairFields.left _ _).symmEq.eqTrans
    ((mapOne .leftCode pair).eqTrans (pairFields.left _ _)))
    ((pairFields.right _ _).symmEq.eqTrans ((mapOne .rightCode pair).eqTrans (pairFields.right _ _)))

def restoreAt {R : Formula n} {es : List Entry} (valid : Valid es) (op ctx : Term n)
    (h : Proof Δ (testAt es op ctx))
    (useEntry : ∀ e ∈ es, e.valid →
      Proof Δ (.imp (.conj (.eq op (.binary (Source.Quote.op e.tree) op ctx))
        (.eq ctx (.binary (Source.Quote.contextP e.ctx) op ctx))) R)) : Proof Δ R :=
  eliminate es op ctx h fun e he =>
    .impIntro (.impElim (PRA.under _ (useEntry e he (valid e he))) (keyParts assumeEq))

end Stock

end TimeTravelZF.Aux.Replay.Numeric.Internal
