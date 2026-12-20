import TimeTravelZF.CertificateDescendConnect

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Descend
open Program Stopping Coding PRLogic
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction.Transfer
open ArithTransfer Rows
open Source.Quote (addr)
open Traversal (Rules)
open Aux.Union (tail)
variable {n m k : Nat} {Γ : Ctx} {A B : Signed.Formula} {f : Rules}
open Scan (cons)
open Scan.MP (fstNode sndNode)
open TreeScan.Travel.Inputs
open TupleCode (call first rest firstEval restEval predEval binaryEval)
open Pattern (eval consEval numeralEval)
open Traversal (choose select)
variable {d : Bool} {ρ : Fin n → Nat} {x y z : Term n} {s a b : Nat}
open AddressCode (ctxCode extend one oneEq quoted quotedValue cell cellEq label labelEq pairEq unpack unpackEq)
variable {C D : F} {u v : Tree} {w l r : Term n}

open AddressCode (liftO liftN liftOEq liftNEq)
def below (d : Bool) (k : Nat) (A : Signed.Formula) (Γ : Ctx) :=
  represents (.var 0) 0 :: side d (k+1) A :: (side (!d) (k+1) A).neg ::
    (Γ.map F.lift).map F.liftN
def inside (x : Term n) :=
  let t := Term.unary .succ (widthAt x)
  cons (.numeral (formulaCode (represents (.var 0) 0)))
    (cons (view (flag x) t (arg x))
      (cons (deny (view (reverseFlag x) t (arg x))) (liftN (liftO (localCtx x)))))
def nextEx (x : Term n) := frame (arg x) (flag x) (.unary .succ (widthAt x)) (inside x)

theorem insideEq (h : eval ρ x = state d k (.ex A) Γ) :
    eval ρ (inside x) = ctxCode (below d k A Γ) := by
  have t := (Traversal.succValue ρ (widthAt x)).trans (congrArg Nat.succ (widthEq h))
  exact extend (numeralEval _ _) (extend (viewEq (flagEq h) t (argEx h))
    (extend (denyEq (viewEq (reverseEq h) t (argEx h))) (liftNEq (liftOEq (ctxEq h)))))

theorem nextExEq (h : eval ρ x = state d k (.ex A) Γ) :
    eval ρ (nextEx x) = state d (k+1) A (below d k A Γ) :=
  frameEq (argEx h) (flagEq h)
    ((Traversal.succValue ρ (widthAt x)).trans (congrArg Nat.succ (widthEq h))) (insideEq h)

def machine (atom binder : Term 3) : Ends := ⟨atom,nextEx (.var 0),binder⟩
variable {atom binder : Term 3}

def Wraps (binder : Term 3) (d : Bool) (k : Nat) (A : Signed.Formula)
    (Γ : Ctx) (u t : Tree) :=
  eval (three (state d k (.ex A) Γ) (program (addr u (below d k A Γ))) 0) binder =
    program (addr t Γ)

theorem wrap (e : Wraps binder d k A Γ u v)
    (h : Computes (machine atom binder).parts.rules d (k+1) A (below d k A Γ) u) :
    Computes (machine atom binder).parts.rules d k (.ex A) Γ v := by
  let p := (machine atom binder).parts
  refine Traversal.Rules.unary (a := program (addr u (below d k A Γ)))
    (p.degree3 (A := A) d k Γ) (small 3 A.code) ?_ ?_
  · rw [p.left3]
    have step := nextExEq (sEq (state d k (.ex A) Γ))
    rw [show eval (single (state d k (.ex A) Γ)) p.binderChild = _ from step]
    exact h
  · rw [p.merge3]
    exact e

structure Wrappers (binder : Term 3) : Prop where
  read : ∀ {n m k : Nat} {Γ : Ctx} {A : Signed.Formula}
    (l : leastInductive k ∈ Γ)
    (a : object k (.ex A) ∈ Γ)
    (b : (numeric Signed.Term.var (.ex A)).neg ∈ Γ)
    (u : Der (n+1) (m+1) (represents (.var 0) 0 :: object (k+1) A ::
      (numeric (under Signed.Term.var) A).neg :: (Γ.map F.lift).map F.liftN)),
    Wraps binder false k A Γ u.erase (readBinder l a b u).erase
  give : ∀ {n m k : Nat} {Γ : Ctx} {A : Signed.Formula}
    (hk : k < n) (l : leastInductive k ∈ Γ)
    (a : numeric Signed.Term.var (.ex A) ∈ Γ)
    (b : (object k (.ex A)).neg ∈ Γ)
    (u : Der (n+1) (m+1) (represents (.var 0) 0 :: numeric (under Signed.Term.var) A ::
      (object (k+1) A).neg :: (Γ.map F.lift).map F.liftN)),
    Wraps binder true k A Γ u.erase (giveBinder hk l a b u).erase

theorem binders (atom : Term 3) (w : Wrappers binder) :
    Binder (machine atom binder).parts.rules := by
  constructor
  · intro n m k Γ A l a b u h
    apply wrap (w.read l a b u)
    rw [show below false k A Γ = represents (.var 0) 0 :: object (k+1) A ::
      (numeric (under Signed.Term.var) A).neg :: (Γ.map F.lift).map F.liftN by
        rw [Matrix.underVar]; rfl]
    exact h
  · intro n m k Γ A hk l a b u h
    apply wrap (w.give hk l a b u)
    rw [show below true k A Γ = represents (.var 0) 0 :: numeric (under Signed.Term.var) A ::
      (object (k+1) A).neg :: (Γ.map F.lift).map F.liftN by
        rw [Matrix.underVar]; rfl]
    exact h

def Emits (atom : Term 3) (d : Bool) (k : Nat) (q : Signed.Atom) (Γ : Ctx) (u : Tree) :=
  eval (three (state d k (.atom q) Γ) 0 0) atom = program (addr u Γ)
structure Atoms (atom : Term 3) : Prop where
  read : ∀ (q : Signed.Atom) {n m k : Nat} {Γ : Ctx} (h : Inputs n m k 0 Signed.Term.var Γ)
    (ht : (Signed.Formula.atom q).arity ≤ k) (hk : k < n) (l : leastInductive k ∈ Γ)
    (a : object k (Signed.Formula.atom q) ∈ Γ) (b : (numeric Signed.Term.var (Signed.Formula.atom q)).neg ∈ Γ),
    Emits atom false k q Γ ((formulas (Signed.Formula.atom q)).read h ht hk l a b).erase
  give : ∀ (q : Signed.Atom) {n m k : Nat} {Γ : Ctx} (h : Inputs n m k 0 Signed.Term.var Γ)
    (ht : (Signed.Formula.atom q).arity ≤ k) (hk : k < n) (l : leastInductive k ∈ Γ)
    (a : numeric Signed.Term.var (Signed.Formula.atom q) ∈ Γ) (b : (object k (Signed.Formula.atom q)).neg ∈ Γ),
    Emits atom true k q Γ ((formulas (Signed.Formula.atom q)).give h ht hk l a b).erase

theorem leaves (binder : Term 3) (h : Atoms atom) (q : Signed.Atom) :
    Both (machine atom binder).parts.rules (.atom q) := by
  let p := (machine atom binder).parts
  constructor
  · intro n m k Γ data ht hk l a b
    refine Traversal.Rules.leaf (p.degree0 false k Γ q) ?_
    rw [p.merge0]
    exact h.read q data ht hk l a b
  · intro n m k Γ data ht hk l a b
    refine Traversal.Rules.leaf (p.degree0 true k Γ q) ?_
    rw [p.merge0]
    exact h.give q data ht hk l a b

def transfer (atom binder : Term 3) := proof (machine atom binder).parts.rules
theorem transferEq (h : Atoms atom) (w : Wrappers binder) (ok : A.arity ≤ k) :
    OpenCode.Reads A ok (transfer atom binder) :=
  proofEq (recurse (leaves binder h) (machine atom binder).negRule
    (machine atom binder).conjRule (binders atom w) A) ok

end TimeTravelZF.Arithmetic.Certificate.Descend