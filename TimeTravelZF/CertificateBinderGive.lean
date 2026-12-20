import TimeTravelZF.CertificateBinderPick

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

def smallPart (j : Nat) :=
  F.all ((inductiveSet 0).imp (F.all ((belongsAt 0 (j+2)).imp (belongsAt 0 1))))
def test (k : Nat) (A : Signed.Formula) :=
  (belongsAt 0 (k+1)).conj (object (k+1) A)
def firstCtx (A : Signed.Formula) (Γ : Ctx) :=
  numeric Signed.Term.var A :: Γ.map F.liftN
def splitCtx (k : Nat) (A : Signed.Formula) (Γ : Ctx) :=
  (test k A).neg :: rep :: numeric Signed.Term.var A :: (Γ.map F.lift).map F.liftN
def memberCtx (k : Nat) (A : Signed.Formula) (Γ : Ctx) :=
  inductiveSet (k+1) :: smallPart (k+1) :: (belongsAt 0 (k+1)).neg :: splitCtx k A Γ
def rowCtx (A : Signed.Formula) (Γ : Ctx) :=
  rep.neg :: F.row (.var 0) 0 :: (firstCtx A Γ).map F.lift
def giveTree (k : Nat) (A : Signed.Formula) (Γ : Ctx) (u v t : Tree) :=
  Tree.witnessN (numeric Signed.Term.var A)
    (pickFor (.var 0) (test k A) (firstCtx A Γ)
      (.split (belongsAt 0 (k+1)) (object (k+1) A)
        (.unpack (inductiveSet (k+1)) (smallPart (k+1)) v) (.keep (below true k A Γ) u)) t)

def memberAt (k n m : Nat) (A : Signed.Formula) (Γ : Ctx) (hk : k < n) (σ : Nat → Num) :=
  representedMember (m := m+1) (n := n+1)
    (Γ := inductiveSet (k+1) :: smallPart (k+1) :: (belongsAt 0 (k+1)).neg ::
      (test k A).neg :: rep :: numeric σ A :: (Γ.map F.lift).map F.liftN)
    (i := .var 0) (x := 0) (w := k+1) (by simp [width]) (Nat.succ_pos _)
    (Nat.succ_lt_succ hk) (List.mem_cons_self ..)
    (tail (tail (List.mem_cons_self ..))) (tail (List.mem_cons_self ..))

def rowAt (n m : Nat) (A : Signed.Formula) (Γ : Ctx) (σ : Nat → Num) :=
  rowRep (m := m+1)
    (Γ := rep.neg :: F.row (.var 0) 0 :: (numeric σ A :: Γ.map F.liftN).map F.lift)
    (i := .var 0) (Nat.succ_pos n)
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)

def raw (k n m : Nat) (A : Signed.Formula) (Γ : Ctx) (hk : k < n) (t : Tree) (σ : Nat → Num) :=
  Tree.witnessN (numeric σ A)
    (pickFor (.var 0) (test k A) (numeric σ A :: Γ.map F.liftN)
      (.split (belongsAt 0 (k+1)) (object (k+1) A)
        (.unpack (inductiveSet (k+1)) (smallPart (k+1)) (memberAt k n m A Γ hk σ).erase)
        (.keep (rep :: numeric σ A :: (object (k+1) A).neg ::
          (Γ.map F.lift).map F.liftN) t)) (rowAt n m A Γ σ).erase)

def memberProof (k n m : Nat) (A : Signed.Formula) (Γ : Ctx) (hk : k < n) :=
  memberAt k n m A Γ hk Signed.Term.var
def rowProof (n m : Nat) (A : Signed.Formula) (Γ : Ctx) :=
  rowAt n m A Γ Signed.Term.var


theorem shellEq (h : C.exN ∈ Γ) (hi : width (.var 0) ≤ m+1)
    (b : D.ex.neg ∈ C :: Γ.map F.liftN)
    (e : Der (n+1) (m+1) (D.neg :: represents (.var 0) 0 :: (C :: Γ.map F.liftN).map F.lift) =
      Der (n+1) (m+1) Δ) (p : Der (n+1) (m+1) Δ)
    (eq : D.neg :: represents (.var 0) 0 :: (C :: Γ.map F.liftN).map F.lift = Δ) :
    (Der.witnessN h (chooseFor hi b (e.mpr p))).erase =
      Tree.witnessN C (pickFor (.var 0) D (C :: Γ.map F.liftN) p.erase
        (rowRep (m := m+1) (Nat.succ_pos n)
          (Γ := (represents (.var 0) 0).neg :: F.row (.var 0) 0 :: (C :: Γ.map F.liftN).map F.lift)
          (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)).erase) := by
  simp only [Der.erase]
  rw [forEq,eraseMpr e p eq]

set_option maxHeartbeats 35000 in
theorem giveErase (hk : k < n) (hl : leastInductive k ∈ Γ)
    (a : numeric Signed.Term.var (.ex A) ∈ Γ)
    (b : (object k (.ex A)).neg ∈ Γ)
    (u : Der (n+1) (m+1) (represents (.var 0) 0 :: numeric (under Signed.Term.var) A ::
      (object (k+1) A).neg :: (Γ.map F.lift).map F.liftN)) :
    (giveBinder hk hl a b u).erase = giveTree k A Γ u.erase
      (memberProof k n m A Γ hk).erase (rowProof n m A Γ).erase := by
  suffices e : (giveBinder hk hl a b u).erase =
      raw k n m A Γ hk u.erase (under Signed.Term.var) by
    exact e.trans (congrArg (raw k n m A Γ hk u.erase) Matrix.underVar)
  unfold giveBinder raw
  dsimp only
  erw [shellEq (C := numeric (under Signed.Term.var) A) (D := test k A) (n := n) (m := m) (Γ := Γ)]
  · simp only [Der.erase,smallPart,test,rep,memberAt,rowAt]
  · simp only [test,List.map_cons,swapMaps,show (numeric (under Signed.Term.var) A).lift =
      numeric (under Signed.Term.var) A from fixNumeric ..]

end TimeTravelZF.Arithmetic.Certificate.BinderCode