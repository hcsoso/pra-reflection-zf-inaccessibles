import TimeTravelZF.CertificatePathDirect
import TimeTravelZF.CertificatePathEnvironment
import TimeTravelZF.CertificateSessionMinimumGuards

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open ClaimCode.Path.ArithmeticRead (direct directValid)
open Template (Ambient)
open Template.Standard (Admissible)
variable {n m : Nat} {Δ : List (Formula n)}

/-- Decode the common data of an induction step even at parameters
    which do not encode a well-formed launch. -/
structure AmbientData (m : Nat) where
  width : Program 1
  contextRaw : Program 1
  argument : Fin m → Program 1

namespace AmbientData

def protect (test : Program 2) (w u b : Program 1) :=
  RootCode.guardP.apply₃ (test.apply₂ u w) u b

def read (test : Program 2) (w u b : Program 1) (p : Term n) :
    Proof Δ (.eq (.unary (protect test w u b) p)
      (RootCode.guardTerm (.binary test (.unary u p) (.unary w p)) (.unary u p) (.unary b p))) := by
  let v : Fin 1 → Term n := Fin.cases p Fin.elim0
  exact ternaryComp RootCode.guardP _ _ _ v (binaryComp test _ _ v (.refl _) (.refl _))
    (.refl _) (.refl _)

def recover (test : Program 2) (w u b : Program 1) (p : Term n)
    (h : Proof Δ (.eq (.binary test (.unary u p) (.unary w p)) .one)) :
    Proof Δ (.eq (.unary (protect test w u b) p) (.unary u p)) :=
  (read test w u b p).eqTrans (RootCode.yes _ _ h)

def valid (test : Program 2) (w u b : Program 1) (p : Term n)
    (h : Proof Δ (.eq (.binary test (.unary b p) (.unary w p)) .one)) :
    Proof Δ (.eq (.binary test (.unary (protect test w u b) p) (.unary w p)) .one) := by
  refine (mapTwo test (read test w u b p) (.refl _)).eqTrans ?_
  let A := Formula.eq (.binary test (.unary u p) (.unary w p)) .one
  refine TreeScan.Orient.split A ?_ ?_
  · exact (mapTwo test (RootCode.yes _ _ (.logical (.premise .zero))) (.refl _)).eqTrans
      (.logical (.premise .zero))
  · exact (mapTwo test (RootCode.no _ _ (.logical (.premise .zero))) (.refl _)).eqTrans
      (PRA.under _ h)

variable (D : AmbientData m)
def context := protect Context.valid D.width D.contextRaw (.zero 1)
def cell (i : Fin m) :=
  protect Expression.valid D.width (D.argument i) (constNat 1 Base.Equations.literal)
def slots (p : Term n) := direct (fun i => Term.unary (D.cell i) p)

def env (p : Term n) : Admissible Δ (D.slots p) (.unary D.width p) := by
  apply directValid
  intro i
  exact valid _ _ _ _ p (moveExpr (constantAt _ (Fin.cases p Fin.elim0)) (literalOk _))

def scope (p : Term n) : Ambient Δ (.unary D.width p) :=
  ClaimCode.Path.fromEnv (g := .unary D.context p) (valid _ _ _ _ p
    ((mapTwo Context.valid (.equation (.zero (Fin.cases p Fin.elim0))) (.refl _)).eqTrans (nilEnv _)))

def scopeEq (p : Term n) :
    Proof Δ (.eq ((D.scope (Δ := Δ) p).tail 0) (.unary D.context p)) := .refl _

def contextAt (p w g : Term n) (hw : Proof Δ (.eq (.unary D.width p) w))
    (hg : Proof Δ (.eq (.unary D.contextRaw p) g)) (ok : Proof Δ (envOk w g)) :
    Proof Δ (.eq (.unary D.context p) g) :=
  (recover _ _ _ _ p ((mapTwo Context.valid hg hw).eqTrans ok)).eqTrans hg

def cellAt (p w t : Term n) (i : Fin m) (hw : Proof Δ (.eq (.unary D.width p) w))
    (ht : Proof Δ (.eq (.unary (D.argument i) p) t)) (ok : Proof Δ (expression w t)) :
    Proof Δ (.eq (D.slots p 0 i) t) :=
  (recover Expression.valid D.width (D.argument i) (constNat 1 Base.Equations.literal) p
    ((mapTwo Expression.valid ht hw).eqTrans ok)).eqTrans ht

theorem subst (ρ : Fin n → Term 2) (p : Term n) (d : Nat) (i : Fin m) :
    (D.slots p d i).subst ρ = D.slots (p.subst ρ) d i := by
  have width : ∀ j, (Pattern.width (.zero : Term n) j).subst ρ = Pattern.width .zero j := by
    intro j
    induction j with
    | zero => exact Term.subst_zero _
    | succ j ih =>
      change (Term.unary .succ (Pattern.width .zero j)).subst ρ = Term.unary .succ (Pattern.width .zero j)
      rw [Term.subst_unary,ih]
  cases d with
  | zero => exact Term.subst_unary _ _ _
  | succ d =>
    simp only [slots,direct,ClaimCode.Path.Fusion.lifted,ClaimCode.Path.raised,
      Term.subst_binary,width,Term.subst_unary]

theorem fixed (x : Term 2) (d : Nat) (i : Fin m) :
    (D.slots (.var (n := 2) 1) d i).subst (Scan.slots x (.var 1)) =
      D.slots (.var 1) d i :=
  D.subst _ _ d i

end AmbientData
end TimeTravelZF.Arithmetic.Certificate.MinimumFold