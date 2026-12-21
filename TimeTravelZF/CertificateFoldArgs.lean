import TimeTravelZF.CertificateFoldAccept

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y a b d i : Term n}

open TreeScan.Travel.Inputs.Archive.Links (compatible sourceF)
open TreeScan.Travel.Inputs.Archive.Links.Cert.Vault.Correspondence (agreement)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (frameOf)
open Pattern (index up)
open Inaccessible.Induction.NumericBridge (quoted)

open TreeScan.Travel (fst snd)
open Target (unaryEq binaryEq)


open TreeScan.Travel.Agreement hiding project
open Walk (Action)
variable {t z : Term n}

open Template (Row Ambient pairMove)
open Template.Standard (Admissible)
variable {σ : Pattern.Slots n 2}

open Recover (ref)
open TreeScan (incBound withinFromSub extendBound)

open Fusion (admissible lifted)
open Script.Scan (nonzeroTerm liveEq)

open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs
variable {g : Term n}

namespace ArithmeticRead
variable {m : Nat} {xs : Fin m → Term n} {p q u v : Term n}
open TupleSyntax (arithmetic bin)

namespace Logic
open Translation (split)
variable {e : Term n} {back : Bool}

open Maximal (existsCode)
open Assembly (row)

namespace Machine
open TreeScan.Travel (pair)
open Atomic (hd tl lhsAt rhsAt tag)
open Script.Scan (scopeValue)
open Bounds (inForm)
variable {r s k : Term n}

def args (w g d x y i s j a b c p q : Term n) : Fin 13 → Term n :=
  Fin.cases w (Fin.cases g (Fin.cases d (Fin.cases x (Fin.cases y (Fin.cases i (Fin.cases s (Fin.cases j (Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases p (Fin.cases q Fin.elim0))))))))))))

def raw (r p q : Term n) :=
  args (W₀ r) (G₀ r) (D₀ r) (X₀ r) (Y₀ r) (I₀ r) (S₀ r) (hd (fst r)) (tl (fst r))
    (lhsAt (fst r)) (rhsAt (fst r)) p q

def argsEq {j c : Term n} (h : Fields Δ r w g d x y (cons j a) i s)
    (left : Proof Δ (.eq (fst a) b)) (right : Proof Δ (.eq (snd a) c))
    (p q : Term n) (k : Fin 13) :
    Proof Δ (.eq (raw r p q k) (args w g d x y i s j a b c p q k)) := by
  have src := (mapOne .pred (h.source.eqTrans (nodeEq j a))).eqTrans (predSucc _)
  have head := (mapOne .leftCode src).eqTrans (pairFields.left j a)
  have tail := (mapOne .rightCode src).eqTrans (pairFields.right j a)
  refine Fin.cases h.width (fun k => ?_) k
  refine Fin.cases h.context (fun k => ?_) k
  refine Fin.cases h.depth (fun k => ?_) k
  refine Fin.cases h.witness (fun k => ?_) k
  refine Fin.cases h.tuple (fun k => ?_) k
  refine Fin.cases h.bound (fun k => ?_) k
  refine Fin.cases h.sign (fun k => ?_) k
  refine Fin.cases head (fun k => ?_) k
  refine Fin.cases tail (fun k => ?_) k
  refine Fin.cases ((mapOne .leftCode tail).eqTrans left) (fun k => ?_) k
  refine Fin.cases ((mapOne .rightCode tail).eqTrans right) (fun k => ?_) k
  refine Fin.cases (.refl p) (fun k => ?_) k
  exact Fin.cases (.refl q) (fun j => Fin.elim0 j) k

theorem rawSub (ρ : Fin m → Term n) (r p q : Term m) :
    (fun i => (raw r p q i).subst ρ) = raw (r.subst ρ) (p.subst ρ) (q.subst ρ) := by
  funext j
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun k => Fin.elim0 k))))))))))))) j <;>
    simp only [raw,args,Fin.cases_zero,Fin.cases_succ,W₀,G₀,D₀,X₀,Y₀,I₀,S₀,state,
      Traverse.base,Traverse.context,Traverse.depth,Traverse.firstArg,Traverse.lastArg,
      fst,snd,hd,tl,lhsAt,rhsAt,Term.subst_unary] <;> rfl

def descend (t : Term 13) := Test.term (t.subst (raw (n := 2) (.var 1) (.var 0) .zero))
def ascend (t : Term 13) := Test.term (t.subst (raw (n := 3) (.var 0) (.var 1) (.var 2)))

def descendEq (t : Term 13) (r p : Term n) :
    Proof Δ (.eq (.binary (descend t) p r) (t.subst (raw r p .zero))) := by
  have e := Test.termEq (Δ := Δ) (Scan.slots p r) (t.subst (raw (.var 1) (.var 0) .zero))
  rw [PRA.Specialize.termComp,rawSub,Term.subst_zero] at e
  exact e

def ascendEq (t : Term 13) (r p q : Term n) :
    Proof Δ (.eq (.ternary (ascend t) r p q) (t.subst (raw r p q))) := by
  have e := Test.termEq (Δ := Δ) (Scan.inputs r p q) (t.subst (raw (.var 0) (.var 1) (.var 2)))
  rw [PRA.Specialize.termComp,rawSub] at e
  exact e

def replace (t : Term 13) {ρ τ : Fin 13 → Term n}
    (h : ∀ j, Proof Δ (.eq (ρ j) (τ j))) : Proof Δ (.eq (t.subst ρ) (t.subst τ)) :=
  (Test.termEq ρ t).symmEq.eqTrans ((Proof.replaceArgs (.refl _) h).eqTrans (Test.termEq τ t))

end Machine

end Logic

end ArithmeticRead

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path