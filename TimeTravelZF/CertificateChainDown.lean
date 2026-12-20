import TimeTravelZF.CertificateChainSchema

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ChainCode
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

def left (p y i g : Term n) :=
  unaryCell 9 (.binary .pairCode p (Literal.numeral i)) (push y g) (clashCell y (deniedCtx y (push y g)))

def descend (x : Term n) :=
  let b := rhs x
  let g := ctx x
  let l := operation left (lhs x) b (variableCode x) g
  cons (dec x) (cons (first (rest x)) (cons (operation deny b g b g)
    (cons (cons b (cons g l)) (stack x))))
def down := Test.term (descend (.var (n := 1) 0))

theorem leftEq {r : Nat} {ρ : Fin r → Nat} {p y i g : Term n} {u v w t : Term r}
    (hp : eval ρ u = term p) (hy : eval ρ v = term y)
    (hi : eval ρ w = term i) (hg : eval ρ t = term g) :
    eval ρ (operation left u v w t) = term (left p y i g) := by
  refine opEq hp hy hi hg ?_
  simp only [left,unaryCell,Stock.cellTerm,clashCell,deniedCtx,push,tagTerm,Literal.numeral,
    Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one,Pattern.substNum,Term.subst]
  rfl

def nextCtx (A : Signed.Formula) (m j : Nat) (xs : List (Term n)) (i g : Term n) :=
  deniedCtx (Specialize.instanceAt A m j xs i) g
def page (A : Signed.Formula) (m j : Nat) (xs : List (Term n)) (i g : Term n) (s : Nat) :=
  let y := Specialize.instanceAt A m j xs i
  save (term y) (term g) (term (left (Specialize.principal A m j xs) y i g)) s

theorem descendEq {r : Nat} {ρ : Fin r → Nat} {u : Term r} {A : Signed.Formula}
    {g i : Term n} {s : Nat}
    (ok : A.arity ≤ m) (sk : Slots (j+1) xs) (len : j+1+xs.length = m)
    (hi : term i = node 0 (j+1)) (h : eval ρ u = init (j+1) A m g s) :
    eval ρ (descend u) = init j A m (nextCtx A m j xs i g) (page A m j xs i g s) := by
  have a := lhsEq ok sk len h
  have b := rhsEq ok sk len hi h
  have v : eval ρ (variableCode u) = term i := by rw [variableCode,consEval,indexEq h,hi]; rfl
  have e : eval ρ (ctx u) = term g := by
    rw [ctx,firstEval,restEval,restEval,h,init,params,sndNode,sndNode,fstNode]
  simp only [descend,consEval,decEq h,denyEq b e,leftEq a b v e,b,e,stack,
    firstEval,restEval,h,init,params,sndNode,fstNode,page,save,nextCtx]

def endCtx (A : Signed.Formula) (m : Nat) :
    List (Term n) → List (Term n) → Term n → Term n
  | [], _, g => g
  | i::todo, xs, g => endCtx A m todo (i::xs) (nextCtx A m todo.length xs i g)

def history (A : Signed.Formula) (m : Nat) :
    List (Term n) → List (Term n) → Term n → Nat → Nat
  | [], _, _, s => s
  | i::todo, xs, g, s => history A m todo (i::xs)
      (nextCtx A m todo.length xs i g) (page A m todo.length xs i g s)

theorem downEq (A : Signed.Formula) (ok : A.arity ≤ m)
    (todo xs : List (Term n)) (g : Term n) (s : Nat) (rev : TupleCode.Reverse todo)
    (sk : Slots todo.length xs) (len : todo.length+xs.length = m) :
    loop down todo.length (init todo.length A m g s) =
      init 0 A m (endCtx A m todo xs g) (history A m todo xs g s) := by
  induction todo generalizing xs g s with
  | nil => rfl
  | cons i todo ih =>
    obtain ⟨hi,tail⟩ := TupleCode.view rev
    rw [List.length_cons] at sk len ⊢
    have e : call down (init (todo.length+1) A m g s) =
        init todo.length A m (nextCtx A m todo.length xs i g) (page A m todo.length xs i g s) := by
      rw [down,callEq]
      exact descendEq ok sk len hi rfl
    rw [enter,e,ih _ _ _ tail (InstanceCode.extend hi sk) (by rw [List.length_cons]; omega),endCtx,history]

end TimeTravelZF.Arithmetic.Certificate.ChainCode