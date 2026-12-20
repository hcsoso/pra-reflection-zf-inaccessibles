import TimeTravelZF.CertificateChainDown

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

def ascend (x : Term n) :=
  let p := first (rest x)
  cons (operation cutCell (first p) (first (rest p)) (rest (rest p)) (first x)) (rest (rest x))
def back := Test.term (ascend (.var (n := 1) 0))

theorem ascendEval {r : Nat} {ρ : Fin r → Nat} {x : Term r} (y g l t : Term n) (s : Nat)
    (h : eval ρ x = node (term t) (save (term y) (term g) (term l) s)) :
    eval ρ (ascend x) = node (term (cutCell y g l t)) s := by
  let p := first (rest x)
  have hp : eval ρ p = node (term y) (node (term g) (term l)) := by
    rw [show p = first (rest x) from rfl,firstEval,restEval,h,save,sndNode,fstNode]
  have hy : eval ρ (first p) = term y := by rw [firstEval,hp,fstNode]
  have hg : eval ρ (first (rest p)) = term g := by rw [firstEval,restEval,hp,sndNode,fstNode]
  have hl : eval ρ (rest (rest p)) = term l := by rw [restEval,restEval,hp,sndNode,sndNode]
  have ht : eval ρ (first x) = term t := by rw [firstEval,h,fstNode]
  unfold ascend
  dsimp only
  rw [consEval,cutEq hy hg hl ht,restEval,restEval,h,save,sndNode,sndNode]

def endProof (A : Signed.Formula) (m : Nat) (todo xs : List (Term n)) (g : Term n) :=
  Specialize.refutation (Specialize.body A m) (todo.reverse ++ xs) (m+1) (endCtx A m todo xs g)

theorem backEq (A : Signed.Formula) (m : Nat)
    (todo xs : List (Term n)) (g : Term n) (s : Nat) :
    loop back todo.length (node (term (endProof A m todo xs g)) (history A m todo xs g s)) =
      node (term (Specialize.chain A m todo xs g)) s := by
  induction todo generalizing xs g s with
  | nil => rfl
  | cons i todo ih =>
    have e : endProof A m (i::todo) xs g =
        endProof A m todo (i::xs) (nextCtx A m todo.length xs i g) := by
      simp only [endProof,List.reverse_cons,List.append_assoc,List.singleton_append,endCtx]
    rw [List.length_cons,TupleCode.advance,history,e,ih,Specialize.chain,Specialize.insert,
      back,callEq]
    let y := Specialize.instanceAt A m todo.length xs i
    exact ascendEval y g (left (Specialize.principal A m todo.length xs) y i g)
      (Specialize.chain A m todo (i::xs) (nextCtx A m todo.length xs i g)) s rfl

def initial (k : Nat) (A : Signed.Formula) (m : Nat) :=
  Specialize.startCtx A m (BookCode.initial k A m)
def lastCtx (k : Nat) (A : Signed.Formula) (m : Nat) :=
  endCtx A m (Reflection.variables m).reverse [] (initial k A m)
def proof (k : Nat) (A : Signed.Formula) (m : Nat) :=
  Specialize.refutation (Specialize.body A m) (Reflection.variables m) (m+1) (lastCtx k A m)

def saved (k : Nat) :=
  let f := Term.binary AuxCode.base (.var (n := 2) 0) (.var 1)
  Term.binary (TupleCode.run down) (.var 0)
    (cons (.var 0) (cons f (cons (BookCode.start k) .zero)))
def resume (k : Nat) (t : Term 2) :=
  first (.binary (TupleCode.run back) (.var 0) (cons t (stack (saved k))))

theorem length (m : Nat) : (Reflection.variables m).reverse.length = m := by
  simp [Reflection.variables]
theorem savedEval (k : Nat) (A : Signed.Formula) (ok : A.arity ≤ m) :
    eval (two m A.code) (saved k) = init 0 A m (lastCtx k A m)
      (history A m (Reflection.variables m).reverse [] (initial k A m) 0) := by
  have e := downEq A ok _ [] (initial k A m) 0 (TupleCode.canonical m)
    (by intro j h; simp at h) (by rw [length]; rfl)
  rw [length] at e
  simp only [saved,runEval,consEval,varEq,Layout.generic,AuxCode.baseEq,
    BookCode.startEval k A ok,zeroEval,packParams]
  exact e

theorem contextEval (k : Nat) (A : Signed.Formula) (ok : A.arity ≤ m) :
    eval (two m A.code) (ctx (saved k)) = term (lastCtx k A m) := by
  simp only [ctx,firstEval,restEval,savedEval k A ok,init,params,fstNode,sndNode]

theorem resumeEval (k : Nat) (A : Signed.Formula) (ok : A.arity ≤ m) {t : Term 2}
    (ht : eval (two m A.code) t = term (proof k A m)) :
    eval (two m A.code) (resume k t) = term (BookCode.chain k A m) := by
  have e := backEq A m (Reflection.variables m).reverse [] (initial k A m) 0
  have h : endProof A m (Reflection.variables m).reverse [] (initial k A m) = proof k A m := by
    rw [endProof,List.reverse_reverse,List.append_nil]; rfl
  rw [h,length] at e
  simp only [resume,firstEval,runEval,consEval,varEq,ht,stack,restEval,savedEval k A ok,init,params,sndNode]
  exact (congrArg fstN e).trans (fstNode _ _)

def root (k : Nat) (u t : Term 2) := BookCode.root k u (resume k t)
theorem rootEval (k : Nat) (A : Signed.Formula) (ok : A.arity ≤ m) {u t : Term 2}
    (hu : eval (two m A.code) u = program (BookCode.address A ok))
    (ht : eval (two m A.code) t = term (proof k A m)) :
    eval (two m A.code) (root k u t) = program (Specialize.rootProgram k A ok) :=
  BookCode.rootEval k A ok hu (resumeEval k A ok ht)

end TimeTravelZF.Arithmetic.Certificate.ChainCode