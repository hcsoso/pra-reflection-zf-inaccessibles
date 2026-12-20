import TimeTravelZF.CertificateBookBad

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.BookCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y : Term n}

open Inaccessible.Induction.Transfer TreeScan
open TreeScan.Library.Encode (val)
open Source.Quote (form lit num mk)
open SourceProgram (P)
open Pattern (eval)
variable {m : Nat}
open SourceProgram (tagged taggedEq paired pairedEq tagCode pairCodeOf tagEq mkEq literal literalEq)
open Aux ZF.Bisimulation
open Script.Counter (matrixCode block bindRev omegaCode)

open GroupCode (operation opEq target log file z)
open Lowering

def context (a g _ _ : Term n) := push a g
def shape (a g p t : Term n) :=
  cutCell a g (unaryCell 1 (push a .zero) (push a g) (lowered p)) t

theorem shapeEq {a g p t : Term m} {u v w x : Term n} {ρ : Fin n → Nat}
    (ha : eval ρ u = term a) (hg : eval ρ v = term g)
    (hp : eval ρ w = term p) (ht : eval ρ x = term t) :
    eval ρ (operation shape u v w x) = term (shape a g p t) := by
  refine opEq ha hg hp ht ?_
  simp only [shape,cutCell,unaryCell,Stock.cellTerm,push,tagTerm,lowered,Term.subst_binary,
    Term.subst_unary,Term.subst_zero,Term.subst_one,Pattern.substNum,Term.subst]
  rfl

def entry (k : Nat) := operation context target (log k) target (log k)
def start (k : Nat) := operation GroupCode.deny book (entry k) book (entry k)
def initial (k : Nat) (A : Signed.Formula) (m : Nat) :=
  push (Assemble.goal A (Reflection.variables m) (z A m)) (file k A m)
theorem entryEval (k : Nat) (A : Signed.Formula) (ok : A.arity ≤ m) :
    eval (two m A.code) (entry k) = term (initial k A m) := by
  have h := GroupCode.targetEval A ok
  have e := GroupCode.logEq k A ok
  refine opEq h e h e ?_
  simp only [initial,context,push,Term.subst_binary,Term.subst]
  rfl

theorem startEval (k : Nat) (A : Signed.Formula) (ok : A.arity ≤ m) :
    eval (two m A.code) (start k) = term (Specialize.startCtx A m (initial k A m)) :=
  GroupCode.denyEq (bookEq _ _) (entryEval k A ok)

def chain (k : Nat) (A : Signed.Formula) (m : Nat) :=
  Specialize.chain A m (Reflection.variables m).reverse []
    (Specialize.startCtx A m (initial k A m))
def address (A : Signed.Formula) (ok : A.arity ≤ m) :=
  Source.Quote.addr (Matrix.book A ok).closed.proof [Matrix.bad A m]
def insert (k : Nat) (u t : Term 2) :=
  operation shape book (entry k) (GroupCode.value u) t

theorem insertEval (k : Nat) (A : Signed.Formula) (ok : A.arity ≤ m) {u t : Term 2}
    (hu : eval (two m A.code) u = program (address A ok))
    (ht : eval (two m A.code) t = term (chain k A m)) :
    eval (two m A.code) (insert k u t) = term (GroupCode.left k A ok) := by
  have e := shapeEq (bookEq m A) (entryEval k A ok) (GroupCode.valueEq hu) ht
  unfold GroupCode.left Specialize.finishTree
  simp only [show (Reflection.variables m).length = m by simp [Reflection.variables]]
  exact e

def root (k : Nat) (u t : Term 2) := GroupCode.root k (insert k u t)
theorem rootEval (k : Nat) (A : Signed.Formula) (ok : A.arity ≤ m) {u t : Term 2}
    (hu : eval (two m A.code) u = program (address A ok))
    (ht : eval (two m A.code) t = term (chain k A m)) :
    eval (two m A.code) (root k u t) = program (Specialize.rootProgram k A ok) :=
  GroupCode.rootEval k A ok (insertEval k A ok hu ht)

end TimeTravelZF.Arithmetic.Certificate.BookCode