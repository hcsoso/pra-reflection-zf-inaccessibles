import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentShape
import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterOpenNumber
import TimeTravelZF.CertificateSessionMinimumSeedProposalStockAccess
import TimeTravelZF.CertificateSessionMinimumSeedScannerEither
import TimeTravelZF.CertificateSessionMinimumSeedSwitchLoop
import TimeTravelZF.CertificateSessionMinimumSeedScannerGenerator
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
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


namespace Descent
open TupleCode (first rest)
open Script.Scan (nonzeroTerm liveEq)
open Traversal (Rules choose)
attribute [local irreducible] Arithmetic.Certificate.program
variable {x y z a b d k s l h j w : Term n}



open Descend (widthAt flag localCtx pos opp deny)
open TreeScan (present)
variable {P : Program 2} {atom binder : Term 3}

open Script.Scan (needLive passLive)
open ArityProgram (formulaArity)
open Descend (arg nextNeg nextConj nextEx)
open Sequence (headEq restEq)

open Descend (route)
variable {j : Nat}

def routeValue (i a b x y : Term n) :=
  Traversal.choose i a (Traversal.choose (.unary .pred i) b
    (Traversal.choose (.unary .pred (.unary .pred i)) x y))
def routeEq {r : Nat} (σ : Fin (r+1) → Term n) (a b x y : Term (r+1)) :
    Proof Δ (.eq (.app (Test.term (route a b x y)) σ)
      (routeValue (kind (σ 0)) (a.subst σ) (b.subst σ) (x.subst σ) (y.subst σ))) := by
  have e := termEq (Δ := Δ) σ (route a b x y)
  simp only [Descend.route,Traversal.choose,TupleCode.first,Term.subst_unary,Term.subst_ternary,Term.subst] at e
  exact e
def atTag (t : Proof Δ (tag s j)) (a b x y : Term n) :
    Proof Δ (.eq (routeValue (kind s) a b x y) (routeValue (.numeral j) a b x y)) :=
  mapThree .ifZero t (.refl _) (mapThree .ifZero (mapOne .pred t) (.refl _)
    (mapThree .ifZero (mapOne .pred (mapOne .pred t)) (.refl _) (.refl _)))

def select {α : Type} (a b x y : α) : Nat → α
  | 0 => a
  | 1 => b
  | 2 => x
  | _ => y

def evaluate (j : Nat) (a b x y : Term n) :
    Proof Δ (.eq (routeValue (.numeral j) a b x y) (select a b x y j)) := by
  cases j with
  | zero => exact zeroBranch _ _
  | succ j =>
    have e := predSucc (Δ := Δ) (Term.numeral j)
    refine (succBranch _ _ _).eqTrans ((mapThree .ifZero e (.refl _)
      (mapThree .ifZero (mapOne .pred e) (.refl _) (.refl _))).eqTrans ?_)
    cases j with
    | zero => exact zeroBranch _ _
    | succ j =>
      have f := predSucc (Δ := Δ) (Term.numeral j)
      refine (succBranch _ _ _).eqTrans ((mapThree .ifZero f (.refl _) (.refl _)).eqTrans ?_)
      cases j with
      | zero => exact zeroBranch _ _
      | succ j => exact succBranch _ _ _

def degree (D : Driver) (e : D.f = (Descend.machine atom binder).parts.rules) (t : Proof Δ (tag s j)) :
    Proof Δ (.eq (D.degree s) (select .zero .one (.numeral 2) .one j)) := by
  unfold Driver.degree
  rw [e]
  have a := routeEq (Δ := Δ) (Fin.cases s Fin.elim0) .zero .one (.numeral 2) .one
  simp only [Term.subst_zero,Term.subst_one,numberSubst] at a
  exact a.eqTrans ((atTag t _ _ _ _).eqTrans (evaluate j _ _ _ _))

theorem negSub (s : Term n) (σ : Fin n → Term m) :
    (nextNeg s).subst σ = nextNeg (s.subst σ) := by
  simp only [nextNeg,Descend.frame,opp,Descend.view,Descend.reverseFlag,Descend.widthAt,Descend.flag,
    localCtx,arg,Traversal.choose,TupleCode.first,rest,cons,Term.subst_binary,Term.subst_ternary,
    Term.subst_unary,Term.subst_zero,Term.subst_one]
theorem conjSub (s a : Term n) (σ : Fin n → Term m) :
    (nextConj s a).subst σ = nextConj (s.subst σ) (a.subst σ) := by
  simp only [nextConj,Descend.frame,Descend.expanded,pos,opp,deny,Descend.lhs,Descend.rhs,Descend.view,
    Descend.reverseFlag,Descend.widthAt,Descend.flag,localCtx,arg,Traversal.choose,TupleCode.first,rest,
    cons,Term.subst_binary,Term.subst_ternary,Term.subst_unary,Term.subst_zero,Term.subst_one,numberSubst]
theorem exSub (s : Term n) (σ : Fin n → Term m) :
    (nextEx s).subst σ = nextEx (s.subst σ) := by
  simp only [nextEx,Descend.frame,Descend.inside,deny,Descend.view,Descend.reverseFlag,
    Descend.widthAt,Descend.flag,localCtx,arg,Traversal.choose,TupleCode.first,rest,AddressCode.liftN,
    AddressCode.liftO,cons,Term.subst_binary,Term.subst_ternary,Term.subst_unary,Term.subst_zero,
    Term.subst_one,numberSubst]

def leftChild (P : Program 2) (atom binder : Term 3) (t : Proof Δ (tag s j)) :
    Proof Δ (.eq ((driver P atom binder).left s)
      (select .zero (nextNeg s) (nextConj s (Descend.lhs s)) (nextEx s) j)) := by
  have e := routeEq (Δ := Δ) (Fin.cases s Fin.elim0) .zero (nextNeg (.var 0))
    (nextConj (.var 0) (Descend.lhs (.var 0))) (nextEx (.var 0))
  simp only [negSub,conjSub,exSub,Descend.lhs,arg,TupleCode.first,rest,Term.subst_unary,
    Term.subst_zero,Term.subst] at e
  exact e.eqTrans ((atTag t _ _ _ _).eqTrans (evaluate j _ _ _ _))

def rightChild (P : Program 2) (atom binder : Term 3) (s : Term n) :
    Proof Δ (.eq ((driver P atom binder).right s) (nextConj s (Descend.rhs s))) := by
  have e := termEq (Δ := Δ) (Fin.cases s Fin.elim0) (nextConj (.var 0) (Descend.rhs (.var 0)))
  simp only [conjSub,Descend.rhs,arg,TupleCode.first,rest,Term.subst_unary,Term.subst] at e
  exact e

theorem combineNegSub (s v : Term n) (σ : Fin n → Term m) :
    (Descend.combineNeg s v).subst σ = Descend.combineNeg (s.subst σ) (v.subst σ) := by
  simp only [Descend.combineNeg,AddressCode.one,AddressCode.label,AddressCode.cell,
    AddressCode.quoted,AddressCode.pair,AddressCode.app,AddressCode.nil,AddressCode.pack,
    opp,Descend.view,Descend.reverseFlag,Descend.widthAt,Descend.flag,localCtx,arg,Traversal.choose,
    TupleCode.first,rest,Term.subst_binary,Term.subst_ternary,Term.subst_unary,Term.subst_one,
    Term.subst_zero,numberSubst]

theorem combineConjSub (s v w : Term n) (σ : Fin n → Term m) :
    (Descend.combineConj s v w).subst σ =
      Descend.combineConj (s.subst σ) (v.subst σ) (w.subst σ) := by
  simp only [Descend.combineConj,Descend.fork,Descend.expanded,AddressCode.unpack,
    AddressCode.one,AddressCode.label,AddressCode.cell,AddressCode.quoted,AddressCode.pair,
    AddressCode.app,AddressCode.nil,AddressCode.pack,Descend.lhs,Descend.rhs,pos,opp,Descend.view,
    Descend.reverseFlag,Descend.widthAt,Descend.flag,localCtx,arg,Traversal.choose,TupleCode.first,
    rest,cons,Term.subst_binary,Term.subst_ternary,Term.subst_unary,Term.subst_one,
    Term.subst_zero,numberSubst]

def merge (P : Program 2) (atom binder : Term 3) (t : Proof Δ (tag s j)) (v w : Term n) :
    let σ := Scan.inputs s v w
    Proof Δ (.eq ((driver P atom binder).f.instruction s v w)
      (select (atom.subst σ) (Descend.combineNeg s v) (Descend.combineConj s v w) (binder.subst σ) j)) := by
  have e := routeEq (Δ := Δ) (Scan.inputs s v w) atom (Descend.combineNeg (.var 0) (.var 1))
    (Descend.combineConj (.var 0) (.var 1) (.var 2)) binder
  rw [combineNegSub,combineConjSub] at e
  exact e.eqTrans ((atTag t _ _ _ _).eqTrans (evaluate j _ _ _ _))
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer