import TimeTravelZF.CertificateObjectLift

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ObjectCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y : Term n}

open Inaccessible.Induction.Transfer
open TreeScan hiding enter ctx
open TreeScan.Library.Encode (val)
open TreeScan.Travel.Inputs TreeScan.Travel.Agreement
open Pattern (eval consEval)
open RootCut (four)
open DenialCode (tagged taggedEq paired pairedEq tagCode pairCodeOf tagEq joinEq)
open Script.Counter (matrixCode block bindRev omegaCode)
open TupleCode (loop advance enter first rest firstEval restEval params save run runEval
  binaryEval call callEq predEval fourEval)
open EmbeddedCode (sameP sameValue matrixValue leastValue)
variable {m : Nat}
open TupleCode (ctx stack zeroEval packParams)
open Lowering
open InstanceCode (Slots)
open GroupCode (opEq operation unaryEval deny denyEq cutEq varEq)
open Aux
variable {k j d : Nat} {xs todo : List (Term n)}
open ChainCode (translate translateEq)
variable {r : Nat} {ρ : Fin r → Nat} {u : Term r} {B : F} {g : Term n} {s : Nat}

def leaf (p y i g : Term n) :=
  unaryCell 7 (Inst.keyTerm p i) (push y g) (clashCell y (deniedCtx y (push y g)))
def descend (x : Term n) :=
  let b := rhs x
  let c := ctx x
  let l := operation leaf (lhs x) b (slot x) c
  cons (dec x) (cons (first (rest x)) (cons (operation deny b c b c)
    (cons (cons b (cons c l)) (stack x))))
def down := Test.term (descend (.var (n := 1) 0))

theorem leafEq {p y i : Term n} {v w t : Term r}
    (hp : eval ρ u = term p) (hy : eval ρ v = term y)
    (hi : eval ρ w = term i) (hg : eval ρ t = term g) :
    eval ρ (operation leaf u v w t) = term (leaf p y i g) := by
  refine opEq hp hy hi hg ?_
  simp only [leaf,Inst.keyTerm,unaryCell,Stock.cellTerm,clashCell,deniedCtx,push,tagTerm,
    Term.subst_binary,Term.subst_zero,Term.subst_one,Pattern.substNum,Term.subst]
  rfl

def nextCtx (B : F) (xs : List (Term n)) (j : Nat) (g : Term n) :=
  Specialize.objectContext (Specialize.inside B j) j xs g
def page (B : F) (xs : List (Term n)) (j : Nat) (g : Term n) (s : Nat) :=
  let a := Specialize.inside B j
  let y := Specialize.formula xs 0 (a.inst j)
  save (term y) (term g) (term (leaf (Specialize.formula xs 0 a) y (.numeral j) g)) s

theorem descendEq (sk : Slots 0 xs) (len : B.num ≤ xs.length)
    (h : eval ρ u = init (j+1) B g s) :
    eval ρ (descend u) = init j B (nextCtx B xs j g) (page B xs j g s) := by
  have a := lhsEq sk len h
  have b := rhsEq sk len h
  have v := slotEq h
  have e : eval ρ (ctx u) = term g := by
    rw [ctx,firstEval,restEval,restEval,h,init,params,sndNode,sndNode,fstNode]
  simp only [descend,consEval,decEq h,denyEq b e,leafEq a b v e,b,e,stack,
    firstEval,restEval,h,init,params,sndNode,fstNode,page,save,nextCtx,Specialize.objectContext]

def endCtx (B : F) (xs : List (Term n)) : Nat → Term n → Term n
  | 0, g => g
  | j+1, g => endCtx B xs j (nextCtx B xs j g)
def history (B : F) (xs : List (Term n)) : Nat → Term n → Nat → Nat
  | 0, _, s => s
  | j+1, g, s => history B xs j (nextCtx B xs j g) (page B xs j g s)

theorem downEq (sk : Slots 0 xs) (len : B.num ≤ xs.length) (j : Nat) (g : Term n) (s : Nat) :
    loop down j (init j B g s) = init 0 B (endCtx B xs j g) (history B xs j g s) := by
  induction j generalizing g s with
  | zero => rfl
  | succ j ih =>
    have e : call down (init (j+1) B g s) = init j B (nextCtx B xs j g) (page B xs j g s) := by
      rw [down,callEq]
      exact descendEq sk len rfl
    rw [enter,e,ih,endCtx,history]

theorem backEq (B : F) (xs : List (Term n)) (j : Nat) (g : Term n) (s : Nat) :
    loop ChainCode.back j (node (term (clashCell (Specialize.formula xs 0 B) (endCtx B xs j g)))
      (history B xs j g s)) = node (term (Specialize.refutation B xs j g)) s := by
  induction j generalizing g s with
  | zero => rfl
  | succ j ih =>
    rw [TupleCode.advance,history,endCtx,ih,Specialize.refutation,ChainCode.back,callEq]
    let a := Specialize.inside B j
    let y := Specialize.formula xs 0 (a.inst j)
    exact ChainCode.ascendEval y g (leaf (Specialize.formula xs 0 a) y (.numeral j) g)
      (Specialize.refutation B xs j (nextCtx B xs j g)) s rfl

end TimeTravelZF.Arithmetic.Certificate.ObjectCode