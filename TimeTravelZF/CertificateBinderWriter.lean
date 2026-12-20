import TimeTravelZF.CertificateBinderChoose

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.BinderCode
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

open Descend
open Der (openBoth)
open AddressCode (liftO liftN liftOEq liftNEq pack packValue witness witnessEq witnessN witnessNEq)
variable {Δ : Ctx} {t : Tree}
open F Relation
variable {i : Num}

def firstLevel (x : Term n) := cons (actual x) (liftN (localCtx x))
def splitTest (x : Term n) := conj (member (widthAt x)) (denied x)
def splitLevel (x : Term n) :=
  double (deny (splitTest x)) marker (liftO (firstLevel x))
def onLeft (x : Term n) := cons (deny (member (widthAt x))) (splitLevel x)
def onRight (x : Term n) := cons (deny (denied x)) (splitLevel x)
def giving (x l r w : Term n) :=
  witnessN (actual x) (localCtx x)
    (chooseObject (.var 0) (splitTest x) (firstLevel x)
      (fork (member (widthAt x)) (denied x) (splitLevel x)
        (unpack (inductivePart (widthAt x)) (otherPart (widthAt x)) (onLeft x) r)
        (keep (onRight x) (inside x) l)) w)

theorem firstLevelEq (h : eval ρ x = state true k (.ex A) Γ) :
    eval ρ (firstLevel x) = ctxCode (firstCtx A Γ) :=
  extend (actualEq h) (liftNEq (ctxEq h))
theorem splitTestEq (h : eval ρ x = state true k (.ex A) Γ) :
    eval ρ (splitTest x) = formulaCode (test k A) :=
  conjEq (memberEq (widthEq h)) (deniedEq h)
theorem swap (k : Nat) (A : Signed.Formula) (Γ : Ctx) :
    (test k A).neg :: rep :: (firstCtx A Γ).map F.lift = splitCtx k A Γ := by
  rw [firstCtx,List.map_cons,swapMaps,show (numeric Signed.Term.var A).lift =
    numeric Signed.Term.var A from fixNumeric ..]
  rfl
theorem splitLevelEq (h : eval ρ x = state true k (.ex A) Γ) :
    eval ρ (splitLevel x) = ctxCode (splitCtx k A Γ) := by
  rw [← swap]
  exact doubleEq (denyEq (splitTestEq h)) (markerEq _) (liftOEq (firstLevelEq h))

theorem givingEq (h : eval ρ x = state true k (.ex A) Γ)
    (a : eval ρ l = program (addr u (below true k A Γ)))
    (b : eval ρ r = program (addr v (memberCtx k A Γ)))
    (c : eval ρ w = program (addr t (rowCtx A Γ))) :
    eval ρ (giving x l r w) = program (addr (giveTree k A Γ u v t) Γ) := by
  have s := splitLevelEq h
  have y := memberEq (widthEq h)
  have z : eval ρ (denied x) = formulaCode (object (k+1) A) := deniedEq h
  have left := unpackEq (inductivePartEq (widthEq h)) (otherPartEq (widthEq h))
    (extend (denyEq y) s) b
  have right := keepEq (extend (denyEq z) s) (insideEq h) a
  have split := forkEq y z s left right
  rw [← swap] at split
  exact witnessNEq (actualEq h) (ctxEq h)
    (chooseObjectEq (i := .var 0) (splitTestEq h) (firstLevelEq h) split c)

def GiveAux (r : Term 3) :=
  ∀ (n m k : Nat) (Γ : Ctx) (A : Signed.Formula) (hk : k < n) (j : Nat),
    eval (three (state true k (.ex A) Γ) j 0) r =
      program (addr (memberProof k n m A Γ hk).erase (memberCtx k A Γ))
def RowAux (w : Term 3) :=
  ∀ (n m k : Nat) (Γ : Ctx) (A : Signed.Formula) (j : Nat),
    eval (three (state true k (.ex A) Γ) j 0) w =
      program (addr (rowProof n m A Γ).erase (rowCtx A Γ))

def writer (r w : Term 3) := giving (.var 0) (.var 1) r w
theorem writerEq {r w : Term 3} (e : GiveAux r) (j : RowAux w)
    (hk : k < n) (hl : leastInductive k ∈ Γ)
    (a : numeric Signed.Term.var (.ex A) ∈ Γ) (b : (object k (.ex A)).neg ∈ Γ)
    (p : Der (n+1) (m+1) (represents (.var 0) 0 :: numeric (under Signed.Term.var) A ::
      (object (k+1) A).neg :: (Γ.map F.lift).map F.liftN)) :
    Wraps (writer r w) true k A Γ p.erase (giveBinder hk hl a b p).erase := by
  rw [giveErase]
  exact givingEq (tEq _ _ _) (aEq _ _ _) (e n m k Γ A hk _) (j n m k Γ A _)

def wrapBoth (l r w : Term 3) :=
  choose (flag (.var 0)) (reader l) (writer r w)
theorem both {l r w : Term 3} (i : ReadAux l) (e : GiveAux r) (j : RowAux w) :
    Wrappers (wrapBoth l r w) := by
  constructor
  · intro n m k Γ A hl a b p
    unfold Wraps wrapBoth
    rw [Traversal.select,flagEq (tEq _ _ _),ite_eq_left (show false.toNat = 0 by rfl)]
    exact readerEq i hl a b p
  · intro n m k Γ A hk hl a b p
    unfold Wraps wrapBoth
    rw [Traversal.select,flagEq (tEq _ _ _),ite_eq_right (show true.toNat ≠ 0 by decide)]
    exact writerEq e j hk hl a b p

end TimeTravelZF.Arithmetic.Certificate.BinderCode