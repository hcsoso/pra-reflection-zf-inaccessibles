import TimeTravelZF.CertificateSessionMinimumSeedScannerBlocks
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
open Program Stopping PRLogic PRA Scan Assembly Coding Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Pattern (Slots Matches eval up)
open Template.Standard (Admissible)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open SeedInput
variable {n m r : Nat} {Δ : List (Formula n)}
set_option maxRecDepth 9000
set_option maxHeartbeats 1000000

namespace Sequence
open Scan.MP (lhs rhs)
open SeedDenotation (tagEq pairEq tagOk pairOk)
open TreeScan.Travel.Agreement hiding project
open TreeScan.Travel.Inputs.Test (termEq)
open Indexed (X W fetch scan)
open Translation (split leftAt rightAt fromLeft fromRight fromTail lhsLt rhsLt)
open Script.Scan (liveEq nonzeroTerm)
variable {w a b x y i j d : Term n} {f g : Program 2}

open TupleCode (first rest ctx stack run blocks build down ascend)
open RootCut (four)
variable {u v z p t h c : Term n}
def base (f : Program 1) (x : Term n) : Proof Δ (.eq (.binary (run f) .zero x) x) :=
  (recBase x (.proj 0) (f.apply₁ (.proj 1))).eqTrans (.equation (.proj 0 _))

def next (f : Program 1) (j x : Term n) :
    Proof Δ (.eq (.binary (run f) (.unary .succ j) x) (.unary f (.binary (run f) j x))) := by
  let σ := Scan.inputs j (.binary (run f) j x) x
  exact (recStep j x (.proj 0) (f.apply₁ (.proj 1))).eqTrans
    (unaryComp f _ σ (.equation (.proj 1 σ)))

theorem fourSub (σ : Fin n → Term m) :
    (fun j => (four a b c d j).subst σ) =
      four (a.subst σ) (b.subst σ) (c.subst σ) (d.subst σ) := by
  funext j
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun j => Fin.elim0 j)))) j <;> rfl

theorem downSub (σ : Fin n → Term m) :
    (TupleCode.descend x).subst σ = TupleCode.descend (x.subst σ) := by
  simp only [TupleCode.descend,cons,build,Pattern.substExpr,fourSub,TupleCode.body,ctx,TupleCode.input,stack,first,rest,
    Term.subst_binary,Term.subst_unary,Term.subst_zero]

theorem backSub (σ : Fin n → Term m) :
    (ascend x).subst σ = ascend (x.subst σ) := by
  simp only [ascend,cons,TupleCode.combine,Pattern.substExpr,fourSub,first,rest,Term.subst_binary,Term.subst_unary]

def downEq (x : Term n) : Proof Δ (.eq (.unary down x) (TupleCode.descend x)) := by
  have e := termEq (Δ := Δ) (Fin.cases x Fin.elim0) (TupleCode.descend (.var 0))
  rw [downSub] at e
  exact e

def backEq (x : Term n) : Proof Δ (.eq (.unary TupleCode.back x) (ascend x)) := by
  have e := termEq (Δ := Δ) (Fin.cases x Fin.elim0) (ascend (.var 0))
  rw [backSub] at e
  exact e

def push (d b c : Term n) := cons d (cons b (cons c .zero))
def state (d b c i : Term n) := Term.binary (run down) i (push d b c)
def page (x : Term n) := cons (TupleCode.input x) (cons (TupleCode.body x) (ctx x))

def desc (d b c i : Term n) :
    Proof Δ (.eq (state d b c (.unary .succ i)) (TupleCode.descend (state d b c i))) :=
  (next down i _).eqTrans (downEq _)

def headEq (e : Proof Δ (.eq x (cons a b))) : Proof Δ (.eq (first x) a) :=
  (mapOne tailP e).eqTrans (pairFields.tailNode a b)
def restEq (e : Proof Δ (.eq x (cons a b))) : Proof Δ (.eq (rest x) b) :=
  (mapOne headP e).eqTrans (pairFields.headNode a b)

def stackNext (d b c i : Term n) :
    Proof Δ (.eq (stack (state d b c (.unary .succ i)))
      (cons (page (state d b c i)) (stack (state d b c i)))) :=
  restEq (restEq (restEq (desc _ _ _ _)))

def combineOk (ha : Proof Δ (expression w a)) (hb : Proof Δ (expression w b))
    (hc : Proof Δ (expression w c)) (hd : Proof Δ (expression w d)) :
    Proof Δ (expression w (TupleCode.combine a b c d)) :=
  Pattern.exprProof (four a b c d)
    (Fin.cases ha (Fin.cases hb (Fin.cases hc (Fin.cases hd (fun i => Fin.elim0 i))))) _

def buildOk (ha : Proof Δ (expression w a)) (hb : Proof Δ (expression w b))
    (hc : Proof Δ (expression w c)) : Proof Δ (expression w (build a b c)) :=
  Pattern.exprProof (four a b c a)
    (Fin.cases ha (Fin.cases hb (Fin.cases hc (Fin.cases ha (fun i => Fin.elim0 i))))) _
end Sequence
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
